# The strict systole gain 37/10000 in every sufficiently large genus

The theorem EveryGenus37.every_genus is in
EveryGenus37/Conclusion.lean. Its precise proposition is
in EveryGenus37/Statement.lean. No result about an infinite subsequence is
a premise.

## Interpretation

The genus threshold is natural, the quantified genus is an integer, and
the inequality is strict. The model in Density.Statement uses the standard
oriented hyperbolic plane and a discrete subgroup of SL₂(ℝ) with free
action and compact connected quotient. Its marking identifies the deck
group with the presentation on g pairs of generators whose ordered
product of commutators is trivial. Density.sys takes the infimum over
all points and all nonidentity deck transformations. The model agrees
with the quotient interpretation in the paper. The formal construction gives
an additive margin of one in natural length.

## Dependency map

The labels A, B and C below group modules by topic. For the precise
imports, see imports.json. The next section distinguishes the results
used by the main theorem from the auxiliary arithmetic estimates.

* A1–A3. PrimeCount uses a central binomial coefficient and bounds its
  prime-power contributions. Seed uses nested prime sets and the
  previously checked Density.Primes second moment on a common range of
  multipliers. Field takes the squarefree kernel, proves ramification and
  inertness, orders the marks and passes them to Tower. ClassNumber
  counts integral ideals via pairs with bounded product. Tower uses the
  finite group obstruction, the quadratic norm and square class bounds
  and Transfer.exact_substage. The degree jump is 240. The two highest
  marks can be reserved.
* A4–A5. Bounds and BoundsReal choose the dyadic stage, row count and
  last feasible doubled prefix. BoundsBox controls the product of the
  coordinates and its distinguished coordinate after one deletion.
* A6. BoundsPacking, BoundsFourier and BoundsIdeal handle the dual lattice
  and fourfold averaging. BoundsMoments, BoundsMatching, BoundsSelection
  and BoundsDisjoint turn the one- and two-slot estimates into one sample
  and actual disjoint pairs. MarkFactors, ActiveRows, SlotMap and Fibres
  construct the residue maps. PrimeGrid and GridSpec combine those maps
  with the detector. Chosen.choose_multiplier supplies a single nonzero
  M simultaneously for the anchor and every deletion. PairLabels turns
  each retained matching into a sign assignment and an involution.
* B7–B9. TraceLocal, TraceReduction, TraceIntegral, TraceSlots,
  TraceSigned and TraceHamilton give local cancellation, integral relative
  trace and its detector, compact-place estimates and the displacement
  argument. TraceIndexLocal, TraceIndex and TraceRatios address the
  simultaneous signed subgroup, the single projective factor and the
  Euler corrections. Primary proves the lower bound on the lcm from
  distinct primary factors, allowing arbitrary overlap elsewhere.
* B10. BoundsCosts and BoundsReal give exact rational endpoint margins
  and convert logarithmic estimates into the available genus and slit
  budget. The coarea identity in BoundsCosts.normalized_bounds remains
  an explicit hypothesis of that lemma.
* C11. Radix and Ledger prove the exact common divisor identity,
  backward reduction, positive degrees and genus ledger. Assembly uses
  Transfer.cyclic_cover, the marked area theorem and the ledger to form
  the two core covers and all auxiliary covers.
* C12. SlitProduct and SlitPairing integrate the paired distance bound.
  SlitDisk, SlitFlow and SlitFrames prove the marginal laws on marked
  surfaces. SlitPlacement proves eventual PlacementAt unconditionally.
  Both distance tests use grids. The resulting absolute factors fit the
  same asymptotic budget.
* C13–C14. Seam defines Matched on actual lifted arcs and states
  SlitSewing with all geometric hypotheses. SlitEmbedded and SlitWinding
  prove facts about embedded lifts and winding. SlitShort.short_contracts
  handles all continuous short loops in a cut piece, including bank and
  tip contacts. SlitParallel.short_parallel uses a short boundary return
  and SlitWord.contracts is the abstract finite-word reduction. BanksPiece
  constructs the compact donor quotient with its boundary circles. The
  gluing, smooth metric and deck group are constructed below.

## Arithmetic used by the main reduction

FullArithmetic.arithmetic discharges Reduction.ArithmeticStep eventually
in n. Reduction.reduction_at chooses a dyadic stage, field, prime exponents,
signature and explicit base. Its proof uses the available sign and index
profiles to produce the exact budget via Realize.realize_profiles.
FullArithmetic.target_of_sewing takes the SlitSewing lemma proved in
GeometricSewing. The conditions
on Matched include all deck translates, all slit offsets and every pair
of different slit labels. Neither an infinite-subsequence systole result
nor the former every-genus theorem enters this construction.

The main theorem uses a different arithmetic construction from the
auxiliary results listed above under A1–A3 and B7–B10.
Field and Tower also handle the fixed 3000-prime seed. The route used
here varies the seed and forces just the active marks and two reserves.
Schedule and Stages implement the new choice with the same denominator
interpolation as A4. The integral quaternion order with parameters −1
and b in Density.Quat has a direct mass bound. OrderBudget and OrderArea
adapt Density.AverageBudget, ArithmeticArea, FromAverage and FromMass to
the smaller discriminant cap. ExplicitBase builds the marked base at
positive level 3. The multiplier is 1 modulo 6 and at every detector slot.
The local counts in TraceQuatCounts cover primes dividing b as well.
TraceArithmetic and GridGap prove the archimedean gap on every retained
profile. TraceCounts and FullArithmetic assemble the simultaneous
factorization, detector cost and Euler bounds. SignCover and OrderBridge
complete an index divisor to the chosen index by a further cyclic cover.
This avoids any surjectivity assumption on the simultaneous reduction.
The anchor saving used in this proof is 1000 bits per degree. The stronger
5000-bit estimate for the alternative coarea formula is separate.

## Gluing the surfaces (C13 and C14)

SlitDirected turns the directed isometric interval embeddings into
oriented frames on the full interval and proves separation of translates.
BanksPiece, BanksJoin, BanksSew and BanksConnected construct the compact
connected Hausdorff space by identifying the doubled banks. The seam
map reverses the sign of the doubled boundary parameter. SlitShort,
SlitWord, SlitCycles and SlitJoined give the short word contraction on
this same space. SlitSys turns local length comparison with arbitrarily
small slack into a lower bound on distances between distinct lifts.

UniformBase records the positive smooth local coefficients and curvature
conditions. UniformGraph through UniformSolve construct a nonnegative
smooth conformal factor and compute its total area by testing against
the constant function. UniformCurvature verifies the tensor curvature.
DevelopSheets, Exhaustion, DevelopModel and UniformCover construct the
smooth covering from the upper half-plane. UniformSpeed, UniformArea,
AtlasJacobian, AtlasMeasure and LocalComparison supply the local speed
and area formulas. MeasuredSections and MarkSewn use the resulting
fundamental domain to recover the exact marking and systole. The theorem
metric_sewing in MetricSewing displays the intermediate premises. UniformAudit
records the conditional theorem and nine component axiom inventories.

## Completion of the geometric argument

BanksGeometry through BanksOutput give the actual charts on the quotient,
identify both donor measures and count 2(r+1) branch points. Each
contributes an additional 2π to the integral of negative curvature
beyond the raw area. ConformalProfile, ConformalDefect, ConformalFlux
and ConformalTotal prove the smooth metric bounds and total integral.
Together with the two donor areas the integral is 4π(p+q+r−1).
ConformalComparison proves the length comparison, including at the tips.

SpinLocal, SpinSection and SpinCharacter turn coherent square roots of
transition derivatives into a covering on the simply connected plane.
SpinDifferential through SpinAssembly obtain a signed lift of the deck
action preserving a chosen section. SpinBanks and SpinLinks identify the
signed transitions from the two marked donor groups. SpinRays, SpinRatio,
SpinGluing and SpinSewn prove compatibility on both rays of every slit,
continuity on chart overlaps and the cocycle law.

ConformalSew combines the geometric, analytic and marking arguments.
GeometricSewing.slit_sewing applies them to the two donors and the
specified slits, obtaining genus p+q+r and systole at least L.
Conclusion applies target_of_sewing to this proof, with no remaining
hypotheses. No numerical threshold for the genus is asserted.

## Audits

ExpandedAudit imports only Statement and proves both directions of the
marked quotient interpretation. IndependentAudit checks the constructed
theorem against the integer and expanded statements. ProofAudit walks
all constants used by the final theorem, including theorem bodies,
checking the axiom set and excluding the two previous final theorems.
The replay version of this tree includes the direct and transitive
dependencies of the final theorem and these audits.
