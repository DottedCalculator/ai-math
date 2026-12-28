# Source references for *Powers of 3/2 and the ideal Waring problem*

The paper cites [S] by source file and line. Each short name below is a unique suffix in [the cited revision](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16). File contents were compared with the Git object identifiers in the source tree. Some citations point inside a proof. The accompanying names give the enclosing declarations.

These links identify the source material used in the manuscript. [Andrew V. Sutherland’s report](https://math.mit.edu/~drew/abc-lean/) concerns the cited library. The additional arguments of this paper require their own review.

## FibreHeight/Poles — Series bounds in a system of discs

`src/New/Lift/FibreHeight/Poles.lean`

- [Line 44](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FibreHeight/Poles.lean#L44) `PoleDiscs`

## Family/Lattice — Restriction along a balanced map

`src/New/ModP/Family/Lattice.lean`

- [Line 341](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Lattice.lean#L341) `joinAlong_leAlong_iff` (declaration at line 334)

## ConditionalProjection — Conditional projection and independent variables

`src/New/Model/Gaussian/Model/ConditionalProjection.lean`

- [Line 146](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Model/ConditionalProjection.lean#L146) `inner_condProj_self`
- [Line 323](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Model/ConditionalProjection.lean#L323) `DependsOnVar.inner_le_of_independent`

## RankModule/Defs — Continuous dimension and the rank module

`src/New/Foundations/RankModule/Defs.lean`

- [Line 107](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/RankModule/Defs.lean#L107) `_root_.RankModule`

## ParabolicBundle/ParabolicDegree — Parabolic degrees and the choice of a fibre

`src/New/ModP/ParabolicBundle/ParabolicDegree.lean`

- [Line 102](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/ParabolicDegree.lean#L102) `le_parabolicDegree_iff_exists_represents` (declaration at line 101)

## Associativity — Associativity for a split triple

`src/Lib/CatZero/Associativity.lean`

- [Line 136](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/CatZero/Associativity.lean#L136) `Splits.coneAdd_assoc`

## Flat — Extending a flat set

`src/Lib/CatZero/Flat.lean`

- [Line 44](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/CatZero/Flat.lean#L44) `IsFlat.adjoin`

## DiscPairing — Local degrees and comparison at a residue disc

`src/New/Lift/Pencil/DiscPairing.lean`

- [Line 101](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/DiscPairing.lean#L101) `localDegree_indicator_add_quotientDegree_le` (declaration at line 90)

## Adelic/Defs — Invariance of the adelic height under local permutations

`src/New/Model/Adelic/Defs.lean`

- [Line 93](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Defs.lean#L93) `AdelicModel` (declaration at line 52)

## BuiltFrom — Local permutations preserve the integral indices

`src/New/Model/Adelic/Lattices/BuiltFrom.lean`

- [Line 192](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Lattices/BuiltFrom.lean#L192) `smul`

## Lattices/Defs — Local lengths of integral matrix images

`src/New/Model/Adelic/Lattices/Defs.lean`

- [Line 41](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Lattices/Defs.lean#L41) `LocalLattices` (declaration at line 38)

## JetCongruence — Taylor translation of jet filtrations

`src/New/Lift/Pencil/JetCongruence.lean`

- [Line 31](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/JetCongruence.lean#L31) `ParabolicBundle.jetFiltration_eq_of_map_step_le`

## PairingPeriodic — Pairing over a residue field with uniform digit periods

`src/New/Zeta/FixedPrime/PairingPeriodic.lean`

- [Line 72](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/FixedPrime/PairingPeriodic.lean#L72) `pairing_coneAdd_digitPoint_eq`
- [Line 118](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/FixedPrime/PairingPeriodic.lean#L118) `pairing_mono`
- [Line 174](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/FixedPrime/PairingPeriodic.lean#L174) `samePairing_add_smul`

## FullNorm/Shear — Two interlacing profiles under a shear

`src/New/Lift/FullNorm/Shear.lean`

- [Line 99](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Shear.lean#L99) `IsPeriodSum.exists_narrowPencil` (declaration at line 84)
- [Line 122](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Shear.lean#L122) `fibre_jetCurve` (declaration at line 119)
- [Line 140](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Shear.lean#L140) `neg_le_inner_redJetCurve`
- [Line 258](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Shear.lean#L258) `SplittingHoms.samePairing_shear`

## FullNorm/Curve — The degree and contact of a pencil of digit flags

`src/New/Lift/FullNorm/Curve.lean`

- [Line 81](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Curve.lean#L81) `IsJetCurve` (declaration at line 73)
- [Line 104](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Curve.lean#L104) `exists_isJetCurve` (declaration at line 98)
- [Line 209](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Curve.lean#L209) `IsJetCurve.samePairing_fibre` (declaration at line 197)

## Orbits — Central elements in the orbit of a uniform period

`src/New/Zeta/FixedPrime/Orbits.lean`

- [Line 415](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/FixedPrime/Orbits.lean#L415) `IsFrobenius.isCentral_smul_periodStack`

## Central — Inner products preserved by reduction at a fixed prime

`src/New/Zeta/FixedPrime/Central.lean`

- [Line 255](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/FixedPrime/Central.lean#L255) `coneAdd_add`

## SubtractInfo — The subtraction of uniform information

`src/New/ModP/Family/SubtractInfo.lean`

- [Line 102](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/SubtractInfo.lean#L102) `LeAlong.of_factorsThrough`
- [Line 137](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/SubtractInfo.lean#L137) `exists_coneAdd_smul_one_eq`

## LocalParabolicDegree — Upper and lower bounds on a local parabolic degree

`src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean`

- [Line 51](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L51) `localParabolicDegree`
- [Line 56](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L56) `localParabolicDegree` (declaration at line 51)
- [Line 83](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L83) `localParabolicDegree_sub_sub_le` (declaration at line 80)
- [Line 127](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L127) `localParabolicDegree_le_inner_fibre`
- [Line 154](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L154) `localParabolicDegree_add_inner_le`

## LimitBundleFiltration — The fibre of a sum and its products

`src/New/ModP/ParabolicBundle/LimitBundleFiltration.lean`

- [Line 114](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LimitBundleFiltration.lean#L114) `limitFibre`
- [Line 151](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LimitBundleFiltration.lean#L151) `norm_limitFibre`
- [Line 210](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/LimitBundleFiltration.lean#L210) `inner_le_inner_fibre`

## Step — The fibre on four linear forms and descent along residue maps

`src/New/Zeta/HeightUpperBound/Tree/Step.lean`

- [Line 141](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Step.lean#L141) `infoComp_add_coneAdd`
- [Line 252](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Step.lean#L252) `fibre_linearForms`
- [Line 309](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Step.lean#L309) `exists_leAlong_fibre`

## Entropy — Subtraction of information and the loss in mass

`src/New/ModP/Family/Entropy.lean`

- [Line 36](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Entropy.lean#L36) `inner_infoComp_one`
- [Line 91](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Entropy.lean#L91) `_root_.Discrete.Uniform.norm_info_sq`
- [Line 230](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Entropy.lean#L230) `CenteredFamily.LeAlong.exists_sub_infoComp` (declaration at line 210)

## Family/Basic — Testing a family against two coordinate maps

`src/New/ModP/Family/Basic.lean`

- [Line 438](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Basic.lean#L438) `inner_prod`
- [Line 460](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Basic.lean#L460) `inner_prod_one` (declaration at line 457)

## HeightUpperBound/Charts — Exchange of digit tests and the missed mass

`src/New/Zeta/HeightUpperBound/Charts.lean`

- [Line 228](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L228) `HasIsometricDigits.add` (declaration at line 205)
- [Line 229](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L229) `HasIsometricDigits.inner_prod_exchange`
- [Line 240](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L240) `HasIsometricDigits.inner_prod_exchange` (declaration at line 229)
- [Line 283](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L283) `HasIsometricDigits.inner_digitFamily_mono`
- [Line 286](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L286) `HasIsometricDigits.inner_digitFamily_mono` (declaration at line 283)
- [Line 313](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L313) `AbsorbsDigits.add`
- [Line 412](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Charts.lean#L412) `missedMass_le_of_absorbsDigits` (declaration at line 407)

## FourLines — Semistability and lower bounds for four lines

`src/New/Zeta/HeightUpperBound/Tree/FourLines.lean`

- [Line 197](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/FourLines.lean#L197) `le_inner_fibre_hnFiltration` (declaration at line 171)
- [Line 245](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/FourLines.lean#L245) `isSemistable`
- [Line 404](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/FourLines.lean#L404) `le_inner_fibre` (declaration at line 394)

## OddPullback — Odd ramification at four harmonic points

`src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean`

- [Line 56](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean#L56) `_root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.exists_le_parabolicDegree`
- [Line 74](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean#L74) `_root_.ParabolicBundle.LimitBundleFiltration.MeetsConditions.exists_le_parabolicDegree` (declaration at line 56)

## Wall — The change of the four weights at a wall

`src/New/Zeta/HeightUpperBound/Tree/Wall.lean`

- [Line 144](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Wall.lean#L144) `IsPeak.hnFiltration_add`
- [Line 285](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Wall.lean#L285) `hnFiltration_eq_const_of_wall` (declaration at line 256)
- [Line 290](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Wall.lean#L290) `isSemistable_wall_of_isPeak`
- [Line 356](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/Tree/Wall.lean#L356) `isSemistable_wall`

## QuadrantDiscs — The four discs and the arithmetic estimate

`src/New/Zeta/HeightUpperBound/QuadrantDiscs.lean`

- [Line 127](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Zeta/HeightUpperBound/QuadrantDiscs.lean#L127) `exists_sizeLE_quadrantDisc`

## CenteredPoint/Main — Additivity of the fibre on disjoint copies

`src/New/ModP/CenteredPoint/Main.lean`

- [Line 103](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/CenteredPoint/Main.lean#L103) `fibre_hnFiltration_copy_coneAdd`

## LinearTorus — Rounding the torus action

`src/New/ModP/SpectralMeasure/Orbit/LinearTorus.lean`

- [Line 124](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Orbit/LinearTorus.lean#L124) `torus_apply_mem_step_orbitMap`

## WittAction/Translation — Translation matrices and their coefficients

`src/New/WittVanishing/JetDuality/WittAction/Translation.lean`

- [Line 54](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L54) `torus_mem_moving`
- [Line 133](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L133) `IsGenericTranslation.of_dvd` (declaration at line 119)
- [Line 255](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/Translation.lean#L255) `IsGenericTranslation.div_mem_raising`

## CenteredPoints — Centred points and orthogonality of copies

`src/New/Lift/FiltrationCone/CenteredPoints.lean`

- [Line 52](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/CenteredPoints.lean#L52) `isSymmetryAction_ofConst` (declaration at line 44)
- [Line 139](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/CenteredPoints.lean#L139) `fibre_hnFiltration_coneAdd`

## Info — Information on independent inputs

`src/New/ModP/Family/Info.lean`

- [Line 105](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L105) `info_eq_point`
- [Line 113](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L113) `info_pair`
- [Line 155](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L155) `info_add_comp_coneAdd_info`
- [Line 163](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Info.lean#L163) `inner_info_nonneg`

## Family/Order — Addition under maps of independent variables

`src/New/ModP/Family/Order.lean`

- [Line 180](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/Order.lean#L180) `leAlong_coneAdd` (declaration at line 179)

## OppositeInfo — Opposite information and splitting on a finite variable

`src/New/ModP/Family/OppositeInfo.lean`

- [Line 39](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L39) `block_neg_eq_coneAdd`
- [Line 47](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L47) `isOpposite_block`
- [Line 55](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L55) `DependsOnVar.neg_inner_info_le_inner_block`
- [Line 91](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L91) `DependsOnVar.inner_block_nonneg`
- [Line 162](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L162) `splits_oppositeInfo`
- [Line 168](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/OppositeInfo.lean#L168) `coneAdd_smul_info_coneAdd_smul_oppositeInfo`

## OsculatingCurve — Osculating curves and comparison of orders

`src/New/ModP/SpectralMeasure/OsculatingCurve.lean`

- [Line 210](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/OsculatingCurve.lean#L210) `orbitDegreeBound_eq`
- [Line 499](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/OsculatingCurve.lean#L499) `le_localParabolicDegree_orbitHNFiltration`
- [Line 633](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/OsculatingCurve.lean#L633) `le_inner_taylorFlag_fibre_hnFiltration` (declaration at line 625)
- [Line 653](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/OsculatingCurve.lean#L653) `le_inner_taylorFlag_fibre_hnFiltration` (declaration at line 625)

## FullNorm/Criterion — Simultaneous residues at different depths

`src/New/Lift/FullNorm/Criterion.lean`

- [Line 60](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Criterion.lean#L60) `red_digitPoint_pi`

## FullNorm/Main — The generic reduction identity at full norm

`src/New/Lift/FullNorm/Main.lean`

- [Line 149](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Main.lean#L149) `of_isSupportedIn`
- [Line 206](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Main.lean#L206) `lifts_and_coneAdd_info_eq`
- [Line 476](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Main.lean#L476) `HasFullNorm.reduce_digitPoint`

## SlopeInequality — Box degrees and comparison of presentations

`src/New/Model/Adelic/Degree/SlopeInequality.lean`

- [Line 53](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L53) `truncatedIndex_le`
- [Line 59](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L59) `truncatedIndex_le` (declaration at line 53)
- [Line 91](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L91) `hasFiniteIndex`
- [Line 99](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L99) `sum_mul_index_le`
- [Line 174](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L174) `deg_add_deg_le`
- [Line 235](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L235) `FitsIn.exists_expand`
- [Line 317](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L317) `boxDeg`
- [Line 337](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L337) `boxDeg_const`
- [Line 374](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L374) `bddAbove_boxDeg`
- [Line 428](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Degree/SlopeInequality.lean#L428) `slope_inequality`

## Adelic/LocalPairing — Mapping conditions on the finite lattices

`src/New/Model/Adelic/LocalPairing.lean`

- [Line 81](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/LocalPairing.lean#L81) `slope_inequality_row`

## IntegralStructure — Truncated local indices and lattice lengths

`src/New/Foundations/Place/IntegralStructure.lean`

- [Line 50](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L50) `lattice`
- [Line 55](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L55) `val_lattice`
- [Line 59](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L59) `isLax_lattice`
- [Line 70](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L70) `lattice_bot`
- [Line 125](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L125) `conditions_lattice`
- [Line 154](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L154) `truncatedIndex_add_sub`
- [Line 161](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L161) `truncatedIndex_mono`
- [Line 171](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/IntegralStructure.lean#L171) `conditions_infKer_sub_mem_Icc`

## Place/Pairing — The local index inequality

`src/New/Foundations/Place/Pairing.lean`

- [Line 85](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/Pairing.lean#L85) `inner_reesFiltration_sub_le`
- [Line 332](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Place/Pairing.lean#L332) `pair_indicator_add_index_le`

## Height/Limit — Representatives and limiting height witnesses

`src/New/Lift/Height/Limit.lean`

- [Line 56](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L56) `IsDefinableApproximation`
- [Line 65](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L65) `fibre_hnFiltration`
- [Line 84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L84) `inf`
- [Line 110](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L110) `eventually_height_truncate_le`
- [Line 123](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L123) `tendsto_pair`
- [Line 144](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L144) `heightWitnesses`
- [Line 150](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L150) `nonneg_of_mem_heightWitnesses`
- [Line 159](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L159) `mem_heightWitnesses_of_represents`
- [Line 189](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L189) `smul_mem_heightWitnesses`
- [Line 204](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L204) `localPerm_smul_mem_heightWitnesses`
- [Line 254](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Limit.lean#L254) `exists_tendsto`

## LimitLattice — Meets, joins, shifts and means in the limit

`src/Lib/ValuedLattice/RealFiltration/LimitLattice.lean`

- [Line 53](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/LimitLattice.lean#L53) `Represents.sup`
- [Line 133](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/LimitLattice.lean#L133) `shift`
- [Line 161](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/LimitLattice.lean#L161) `inner_shift` (declaration at line 155)

## FiltrationPairing — Monotone local differences and the chain formula

`src/New/Foundations/Filtration/FiltrationPairing.lean`

- [Line 45](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean#L45) `FiltrationPairing` (declaration at line 39)
- [Line 48](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean#L48) `FiltrationPairing` (declaration at line 39)
- [Line 70](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean#L70) `pair_indicator_top`
- [Line 79](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean#L79) `shift_right`
- [Line 96](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/FiltrationPairing.lean#L96) `scale`

## BusemannPairing — Continuity in the second argument

`src/New/Foundations/Filtration/BusemannPairing.lean`

- [Line 72](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L72) `BusemannPairing` (declaration at line 56)
- [Line 118](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L118) `sub_sub_le_sqrt`
- [Line 134](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L134) `sub_sub_le`
- [Line 145](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L145) `pair_sub_pair_le_mul_dist_right`
- [Line 204](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L204) `pair_add_inner_le_pair_coneAdd_of_pair_le`
- [Line 226](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Foundations/Filtration/BusemannPairing.lean#L226) `ofPoint`

## FiltrationCone/LocalPairing — Preserved pairs and removal of an independent information point

`src/New/Lift/FiltrationCone/LocalPairing.lean`

- [Line 89](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L89) `red_point`
- [Line 131](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L131) `isOpposite_red` (declaration at line 118)
- [Line 146](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L146) `PreservesInner.red_coneAdd`
- [Line 174](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L174) `isOpposite_red_coneAdd`
- [Line 193](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L193) `isOpposite_red_info` (declaration at line 192)
- [Line 227](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L227) `le_pairing_coneAdd_right`
- [Line 239](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L239) `samePairing_of_norm_sq_add_le`
- [Line 292](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L292) `pairing`
- [Line 309](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L309) `_root_.FiltrationCone.pairing_localPerm_smul`
- [Line 332](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L332) `isLocalPairing_pairing`
- [Line 336](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FiltrationCone/LocalPairing.lean#L336) `isLocalPairing_inner_red`

## EntropyCone — Products and sums on independent variables

`src/New/ModP/Family/EntropyCone.lean`

- [Line 229](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/EntropyCone.lean#L229) `inner_coneAdd_left`
- [Line 258](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/Family/EntropyCone.lean#L258) `coneAdd_coneAdd_coneAdd_comm` (declaration at line 257)

## DigitPoint/Basic — Bounds for the inner product with an opposite information point

`src/New/Lift/DigitPoint/Basic.lean`

- [Line 136](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L136) `digitPoint_linearMap`
- [Line 146](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L146) `digitPoint_smul_right`
- [Line 152](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L152) `dist_digitPoint_le_mul_sqrt_entropy`
- [Line 169](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L169) `inner_limitDigitFiltration_le_inner_digitPoint`
- [Line 191](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L191) `norm_digitPoint_le`
- [Line 220](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L220) `neg_profileMass_le_inner_digitPoint`
- [Line 248](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L248) `hasFullNorm_and_reduce_eq`
- [Line 259](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L259) `HasFullNorm.profileInner_le_inner_of_eq_comp`
- [Line 270](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L270) `HasFullNorm.profileInner_le_inner_digitPoint`
- [Line 279](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/Basic.lean#L279) `HasFullNorm.inner_digitPoint_info`

## Pencil/Pairs — Additivity of the profiles for tuples of pairs

`src/New/Lift/Pencil/Pairs.lean`

- [Line 46](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Pairs.lean#L46) `isCondition_of_absorbsTranslation`

## Pencil/Reduction — Reduction of the bundle filtration and its parabolic degree

`src/New/Lift/Pencil/Reduction.lean`

- [Line 99](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Reduction.lean#L99) `parabolicDegree_le_redBundleFiltration`
- [Line 136](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Reduction.lean#L136) `discPairing`

## Conditions — Reduction with three distinct finite residues

`src/New/Lift/Pencil/Conditions.lean`

- [Line 84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Conditions.lean#L84) `degreeLE_red`
- [Line 110](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Conditions.lean#L110) `add_sum_sub_le_of_condition_infty` (declaration at line 91)
- [Line 122](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Conditions.lean#L122) `le_localParabolicDegree`
- [Line 168](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Pencil/Conditions.lean#L168) `le_of_le_degree_red`

## DigitFiltration — Exchange with arbitrary full-norm noise

`src/New/Lift/DigitPoint/DigitFiltration.lean`

- [Line 458](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L458) `HasFullNorm.le_inner_limitDigitFiltration` (declaration at line 444)
- [Line 490](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L490) `absorbsTranslation_info`
- [Line 515](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L515) `coneAdd`
- [Line 542](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L542) `of_le`
- [Line 716](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L716) `exchangedByNoise_limitDigitFiltration`
- [Line 799](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L799) `comp_of_le`
- [Line 808](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L808) `of_le_smul`
- [Line 816](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/DigitFiltration.lean#L816) `limitDigitFiltration_add`

## Residue/Main — Weights which are sums of periods

`src/New/Lift/Residue/Main.lean`

- [Line 398](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Residue/Main.lean#L398) `IsPeriodSum.red_digitPoint_eq_red_info` (declaration at line 383)

## Subspaces — The two filtrations of a grading

`src/New/ModP/SpectralMeasure/Orbit/Subspaces.lean`

- [Line 172](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Orbit/Subspaces.lean#L172) `isFlat_signedFiltrations`
- [Line 249](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Orbit/Subspaces.lean#L249) `apply_eq_orbitMap` (declaration at line 239)
- [Line 320](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Orbit/Subspaces.lean#L320) `family_orbitMap_coneAdd`

## SpectralMeasure/Vector — The full information of a tuple

`src/New/ModP/SpectralMeasure/Vector.lean`

- [Line 177](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Vector.lean#L177) `isSelfAbsorbing_piFiltration` (declaration at line 166)

## DigitExtension — Construction of the lines of a block

`src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean`

- [Line 103](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean#L103) `orbitMap_slopeLine`
- [Line 160](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/WittAction/DigitExtension.lean#L160) `exists_distributionModel`

## SpectralMeasure/Laws — Shears and the Gram identity for spectral profiles

`src/New/ModP/SpectralMeasure/Laws.lean`

- [Line 145](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Laws.lean#L145) `filtration_add_mul_coneAdd`
- [Line 192](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/SpectralMeasure/Laws.lean#L192) `inner_filtration`

## Rules — Full norm, jet weights and absorption by information points

`src/New/Lift/FullNorm/Rules.lean`

- [Line 71](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L71) `inner_digitPoint_of_le`
- [Line 84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L84) `of_norm_eq`
- [Line 89](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L89) `absorbsTranslation`
- [Line 95](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L95) `digitPoint_eq_info_of_isPeriodSum`
- [Line 126](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L126) `digitPoint_add_coneAdd_info`
- [Line 134](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L134) `add_of_independent`
- [Line 149](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L149) `inner_digitPoint_add_nonpos`
- [Line 165](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L165) `linearMap`
- [Line 172](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L172) `chart_comp`
- [Line 179](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L179) `isLocalDegreeCondition_digitPoint`
- [Line 188](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L188) `le_inner_fibre_hnFiltration`
- [Line 202](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L202) `inner_digitPoint`
- [Line 214](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L214) `digitPoint_sumElim`
- [Line 252](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L252) `inner_digitPoint_nonneg`
- [Line 404](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L404) `digitPoint_eq_info`
- [Line 412](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Rules.lean#L412) `hasFullNorm_val`

## Pencil/Law — Pencil law with individual jump bounds

`src/New/Model/Adelic/Pencil/Law.lean`

- [Line 220](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Law.lean#L220) `height_fibre_harderNarasimhanFiltration_sub_pair_le`
- [Line 244](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Law.lean#L244) `height_fibre_harderNarasimhanFiltration_sub_pair_le` (declaration at line 220)
- [Line 294](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Law.lean#L294) `exists_mem_reesHom_and_pair_le` (declaration at line 283)
- [Line 353](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Law.lean#L353) `sum_pair_shift_le` (declaration at line 352)

## DigitPoints — Removal of an independent summand

`src/New/Lift/Height/DigitPoints.lean`

- [Line 81](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/DigitPoints.lean#L81) `HasFullNorm.lipschitzHeight_coneAdd_le_of_cut`
- [Line 96](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/DigitPoints.lean#L96) `HasFullNorm.lipschitzHeight_coneAdd_le_of_cut` (declaration at line 81)
- [Line 106](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/DigitPoints.lean#L106) `HasFullNorm.lipschitzHeight_coneAdd_le_of_cut` (declaration at line 81)

## DivisorPairing — Excess of the divisor pairing

`src/New/WittVanishing/DigitHeight/DivisorPairing.lean`

- [Line 63](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L63) `divisorPairing`
- [Line 69](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L69) `divisorPairing_pair`
- [Line 70](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L70) `divisorPairing_pair` (declaration at line 69)
- [Line 183](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L183) `excess_le_add_sqrt`

## Distributive — Distributivity across the blocks

`src/New/WittVanishing/JetDuality/Distributive.lean`

- [Line 41](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Distributive.lean#L41) `iInf_step_inf_iSup_step_le`
- [Line 100](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Distributive.lean#L100) `prod_zero_add_shear_pow`
- [Line 117](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Distributive.lean#L117) `inner_coneAdd_pow_mul`

## DistributionModel — Projections to levels and the orders of their images

`src/New/WittVanishing/JetDuality/DistributionModel.lean`

- [Line 62](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/DistributionModel.lean#L62) `DistributionModel`
- [Line 163](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/DistributionModel.lean#L163) `mem_distributionsAt` (declaration at line 159)

## FullNorm/Interpolation — The value of the parabolic conditions at the nodes

`src/New/Lift/FullNorm/Interpolation.lean`

- [Line 52](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Interpolation.lean#L52) `IsInterlacedWithSmallGaps` (declaration at line 45)
- [Line 79](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Interpolation.lean#L79) `IsDegreeBalancedBy.forcesLocalParabolicDegree` (declaration at line 73)
- [Line 117](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Interpolation.lean#L117) `fibre_hnFiltration_eq_coneAdd`
- [Line 138](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/FullNorm/Interpolation.lean#L138) `fibre_hnFiltration_eq_coneAdd` (declaration at line 117)

## Adelic/Main — Construction of the adelic model

`src/New/Model/Adelic/Main.lean`

- [Lines 47–48](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Main.lean#L47) Definition of the row size in the module overview.
- [Line 83](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Main.lean#L83) `AdelicModel.nonempty`

## OfLogVolume — Truncation using the site variance

`src/New/Model/Gaussian/Model/OfLogVolume.lean`

- [Line 178](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Model/OfLogVolume.lean#L178) `dist_truncate_sq_le`

## Capacity — Local costs in the slope inequalities

`src/New/Model/Adelic/Pencil/Capacity.lean`

- [Line 171](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Capacity.lean#L171) `sum_sub_le_adelicDeg_top`
- [Line 443](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Capacity.lean#L443) `capacity_bound`
- [Line 465](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Adelic/Pencil/Capacity.lean#L465) `capacity_bound` (declaration at line 443)

## HNFiltration/Basic — The mean of the auxiliary weights

`src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean`

- [Line 147](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L147) `fibre_hnFiltration_pullback`
- [Line 180](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L180) `fibre_hnFiltration_mobius`
- [Line 189](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L189) `dist_hnFiltration_le`
- [Line 199](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L199) `dist_fibre_hnFiltration_le`
- [Line 221](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L221) `sum_inner_le_inner_fibre_hnFiltration`
- [Line 228](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L228) `parabolicDegree_add_sum_inner_le`
- [Line 264](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L264) `norm_hnFiltration_sumElim_sq_le`
- [Line 345](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L345) `fibre_hnFiltration_coneAdd_smul_of_inner_le`
- [Line 354](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L354) `hnFiltration_coneAdd_smul_eq_const`

## DigitPoint/ParabolicDegree — Testing the fibre against a digit point

`src/New/Lift/DigitPoint/ParabolicDegree.lean`

- [Line 184](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/ParabolicDegree.lean#L184) `exists_leAlong_hnFibreInUnit` (declaration at line 169)
- [Line 225](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/DigitPoint/ParabolicDegree.lean#L225) `le_inner_reduce_fibre_hnFiltration`

## Lipschitz — Lipschitz heights, translations and the comparison over the rationals

`src/New/Lift/Height/Lipschitz.lean`

- [Line 101](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L101) `lipschitzHeight`
- [Line 214](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L214) `IsDefinableApproximation.eventually_lt_height`
- [Line 266](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L266) `mem_closure_heightWitnesses`
- [Line 374](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L374) `lipschitzHeight_fibre_hnFiltration_le_of_forall_le`
- [Line 487](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L487) `lipschitzHeight_condProj_le`
- [Line 576](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L576) `lipschitzHeight_inf_le`
- [Line 615](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L615) `lipschitzHeight_point`
- [Line 620](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Height/Lipschitz.lean#L620) `lipschitzHeight_info`

## Residue/OneDigit — One digit in the one-dimensional case

`src/New/Lift/Residue/OneDigit.lean`

- [Line 71](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Lift/Residue/OneDigit.lean#L71) `hasFullNorm_and_reduce_eq_of_red_eq`

## Sum — Addition of filtrations

`src/Lib/ValuedLattice/RealFiltration/Sum.lean`

- [Line 78](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/ValuedLattice/RealFiltration/Sum.lean#L78) `step_inf_step_le_step_coneAdd`

## ProjectionsAndTails — Truncation at the smaller one-digit level

`src/New/WittVanishing/DigitHeight/ProjectionsAndTails.lean`

- [Line 84](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/ProjectionsAndTails.lean#L84) `dist_condProj_coneAdd_truncate_le`
- [Line 148](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/DigitHeight/ProjectionsAndTails.lean#L148) `HasFullNorm.dist_truncate_le` (declaration at line 140)

## Margins — The size required before and after the cell count

`src/New/WittVanishing/JetDuality/Margins.lean`

- [Line 44](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Margins.lean#L44) `Margins`

## Eliminant — Coefficient matrices

`src/New/WittVanishing/JetElimination/Eliminant.lean`

- [Line 217](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetElimination/Eliminant.lean#L217) `exists_det_heavy_rows`

## Cell — Cells, dimension and the common distributive lattice

`src/New/WittVanishing/JetDuality/Cell.lean`

- [Line 296](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Cell.lean#L296) `cellProbability_congr`
- [Line 370](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Cell.lean#L370) `relVal_le_add_sum_cellProbability` (declaration at line 346)
- [Line 382](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Cell.lean#L382) `relVal_le_add_sum_cellProbability` (declaration at line 346)

## JetDuality/Main — Uniformity under a change of origin

`src/New/WittVanishing/JetDuality/Main.lean`

- [Line 72](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/JetDuality/Main.lean#L72) `distributionFiltrations_shear_cast`

## ReductionWithNoise — Meets, joins and limits of relative values

`src/New/WittVanishing/FiltrationLiouville/ReductionWithNoise.lean`

- [Line 130](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/FiltrationLiouville/ReductionWithNoise.lean#L130) `shift`

## ModPrimes — The corner, reductions, heights and translations

`src/New/WittVanishing/FiltrationLiouville/ModPrimes.lean`

- [Line 81](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/WittVanishing/FiltrationLiouville/ModPrimes.lean#L81) `exists_corner_eventually_jetDuality` (declaration at line 69)
