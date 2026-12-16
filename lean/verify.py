"""Offline sequential replay of the private EveryGenus37 source bundle.

Run from its extracted root. Dependencies outside this archive are exactly
the pinned Lean distribution and the built Git packages in the manifest.
A new run refuses all existing local outputs. Use --resume explicitly to
continue an interrupted run after checking its sources and object digests.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, subprocess, sys, time
root=Path(__file__).resolve().parent
os.chdir(root)
if hasattr(sys.stdout,'reconfigure'):sys.stdout.reconfigure(encoding='utf-8')
def require(test,msg):
    if not test:raise SystemExit(msg)
def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for x in iter(lambda:f.read(1<<20),b''):h.update(x)
    return h.hexdigest()
def output(cmd):
    return subprocess.check_output(cmd,encoding='utf-8').strip()
def stamp():
    return time.strftime('%Y-%m-%dT%H:%M:%S%z')
p=argparse.ArgumentParser()
p.add_argument('--packages',type=Path,default=Path('.lake/packages'))
p.add_argument('--lean',default='lean')
p.add_argument('--resume',action='store_true')
p.add_argument('--threads',type=int,default=2,choices=[1,2])
args=p.parse_args()
require(__debug__,'Run without Python optimization flags.')
require(Path('SHA256SUMS').is_file(),'Run the copy in the extracted source bundle.')
inputs={}
for line in Path('SHA256SUMS').read_text('utf-8').splitlines():
    digest,f=line.split('  ',1)
    require(sha(f)==digest,'Source checksum mismatch: '+f)
    inputs[f]=digest
require(inputs['EveryGenus37/Statement.lean']==Path('pin.txt').read_text().strip().lower(),'Statement pin mismatch')
lean=shutil.which(args.lean)
require(lean,'Lean executable not found')
version=output([lean,'--version'])
require('4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version,'Wrong toolchain: '+version)
plan=json.loads(Path('plan.json').read_text('utf-8'))
work=root/'replay-37'
lib=work/'lib'
logs=work/'logs'
pkgs=args.packages.resolve()
libs=[lib]
for dep in json.loads(Path('lake-manifest.json').read_text('utf-8'))['packages']:
    require(dep['type']=='git','Unpinned local package')
    d=pkgs/dep['name']
    git=['git','-c','safe.directory='+d.as_posix(),'-C',str(d)]
    require(output(git+['rev-parse','HEAD'])==dep['rev'],'Wrong dependency: '+dep['name'])
    folder=d/'.lake/build/lib/lean'
    if dep['name']=='Cli' and not folder.is_dir():
        print('Pinned Cli checkout has no objects. No Cli imports are required by this proof.',flush=True)
        continue
    require(folder.is_dir(),'Missing built dependency: '+str(folder))
    libs.append(folder)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS=str(args.threads))
for k in ['LEAN_SRC_PATH','LEAN_SYSROOT','LEAN_OPTS']:
    env.pop(k,None)
manifest=sha('SHA256SUMS')
if args.resume:
    require((work/'source.sha256').read_text().strip()==manifest,'Resume source mismatch')
    require(not (work/'PASS.json').exists(),'Already completed. Extract afresh for a new run.')
else:
    require(not work.exists(),'Replay directory exists. Extract afresh or use --resume.')
    work.mkdir()
    (work/'source.sha256').write_text(manifest+'\n',encoding='ascii')
lib.mkdir(exist_ok=True)
logs.mkdir(exist_ok=True)
done=work/'completed.jsonl'
records=[json.loads(s) for s in done.read_text('utf-8').splitlines()] if done.exists() else []
def objects(obj):
    return {f.relative_to(lib).as_posix():sha(f) for f in sorted(obj.parent.glob(obj.stem+'.*'))
            if f.is_file() and ('.olean' in f.suffixes or f.suffix=='.ir')}
def src(n):
    return Path(n.replace('.','/')+'.lean')
def validate_audit(s):
    matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s)
    matches.extend((n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",s))
    expected={'EveryGenus37.every_genus','EveryGenus37.Target','Density.Surface','Density.sys',
              'Density.displacements','Density.SurfaceGroup','Density.relator'}
    expected.update('EveryGenus37.Audit.'+n for n in ('integer_readback','metric_readback',
        'action_readback','expanded_readback','integer_every_genus','marked_quotient_every_genus'))
    require({n for n,_ in matches}==expected and len(matches)==len(expected),'Audit inventory mismatch')
    allowed={'propext','Classical.choice','Quot.sound'}
    for n,axs in matches:
        actual={a.strip() for a in axs.split(',') if a.strip()}
        require(actual<=allowed,'Unexpected axiom list for '+n+': '+axs)
        if n.endswith('every_genus'):require(actual==allowed,'Unexpected theorem inventory: '+n)
    require('sorryAx' not in s,'Placeholder in audit')
    return matches
nmax=len(plan)
require(len(records)<=nmax,'Overlong progress ledger')
print(stamp(),version,'source manifest',manifest,flush=True)
print('Replay from',len(records),'of',nmax,'finished modules',flush=True)
for i,name in enumerate(plan):
    f=src(name)
    o=lib/f.with_suffix('.olean')
    log=logs/(name+'.txt')
    if i<len(records):
        r=records[i]
        require(r['module']==name and sha(log)==r['log'] and o.is_file() and
                objects(o)==r['objects'],'Resume output mismatch: '+name)
        continue
    if (work/'PAUSE').exists():raise SystemExit('Stopped before '+name)
    require(sha(f)==inputs[f.as_posix()],'Changed source: '+str(f))
    o.parent.mkdir(exist_ok=True,parents=True)
    flags=['-j'+str(args.threads),'-DwarningAsError=true']
    if name.startswith('Transfer.Sew.'):
        flags+=['-Dweak.linter.style.haveILetI=false','-Dweak.linter.shared.anchorPurity=false']
    print(stamp(),str(i+1)+'/'+str(nmax),name,flush=True)
    start=time.monotonic()
    with log.open('wb') as out:
        result=subprocess.run([lean,*flags,'-o',str(o),str(f)],env=env,stdout=out,stderr=subprocess.STDOUT)
    if result.returncode or not o.is_file():
        print(log.read_text('utf-8',errors='replace')[-4000:],flush=True)
        raise SystemExit('Lean rejected '+name)
    if name=='EveryGenus37.IndependentAudit':validate_audit(log.read_text('utf-8'))
    require(sha(f)==inputs[f.as_posix()],'Source changed during build: '+str(f))
    r=dict(module=name,completed=stamp(),seconds=round(time.monotonic()-start,2),
           source=inputs[f.as_posix()],objects=objects(o),log=sha(log))
    with done.open('a',encoding='utf-8') as out:
        out.write(json.dumps(r,separators=(',',':'))+'\n')
for f,digest in inputs.items():require(sha(f)==digest,'Changed during build: '+f)
audit=(logs/'EveryGenus37.IndependentAudit.txt').read_text('utf-8')
report=dict(completed=stamp(),version=version,manifest=manifest,modules=nmax,
            ledger=sha(done),axioms=validate_audit(audit),started_with_completed_modules=len(records))
(work/'PASS.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(json.dumps(report,indent=2))
