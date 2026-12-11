/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTameConductor
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurvePunctureConductor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierConstantCurve
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleOddCoverCompactTrace
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact

/-! First compact cohomology of augmentation coefficients on rational covers
of the twice-punctured geometric projective line. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

variable {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
local notation "M" => ModuleCat.{0} S
local notation "L" X:arg => (constantSheaf (Scheme.smallEtaleTopology X) M).obj (ModuleCat.of S S)
local notation "X" => binaryProjectiveLine K
variable {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]

private def binaryEquiv {A B : Type} [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    (e : A ≃+ B) : A ≃ₗ[ZMod 2] B := { e with map_smul' := ZMod.map_smul e.toAddMonoidHom }

private theorem twoPuncture_constant_card (idx : Option Unit ≃ punctures K j) :
    Nat.card ((fourierCompactModuleFunctor j S 1).obj (L U)) = Nat.card S := by
  let e := projectiveLine_compactFirst_coordinates K j idx
  let l : constantCompactGroup j (ModuleCat.of (ZMod 2) (ZMod 2)) 1 ≃ₗ[ZMod 2] (Unit → ZMod 2) :=
    binaryEquiv (A:=constantCompactGroup j (ModuleCat.of (ZMod 2) (ZMod 2)) 1) e
  have one : finrank S (constantCompactGroup j (ModuleCat.of S S) 1) = 1 := by
    rw [constantCompact_rank j S _ 1,l.finrank_eq]
    simp
  have : Module.Finite S (constantCompactGroup j (ModuleCat.of S S) 1) := Module.finite_of_finrank_eq_succ one
  change Nat.card (constantCompactGroup j (ModuleCat.of S S) 1) = _
  rw [Module.natCard_eq_pow_finrank (K:=S),one,pow_one]

variable (V : U.Etale) {T : U.Etale} {I : Type} [Fintype I]
    (sheet : I → (T ⟶ V)) (surj : Function.Surjective T.hom) (enum : enumeratesCoverSheets V sheet)
local notation "P" => (coverDirectImage M V).obj ((L U).over V)
local notation "tr" => finiteCoverModuleTrace V sheet surj enum (L U)
variable (i : V.left ⟶ binaryProjectiveLine K) [IsOpenImmersion i] (f : binaryProjectiveLine K ⟶ binaryProjectiveLine K) [IsFinite f]
    (sq : IsPullback V.hom i j f)

include sq in
/-- If the cover also compactifies to a rational line with two punctures, compact Shapiro
identifies the order of its permutation cohomology with the order of the coefficient field. -/
theorem rationalCover_twoPuncture_firstCard (idx : Option Unit ≃ punctures K i) :
    Nat.card ((fourierCompactModuleFunctor j S 1).obj (P)) = Nat.card S := by
  let forget := sheafCompose (X).smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
  let F := fourierCompactModuleFunctor j S 1
  let g := F.mapIso (geometricConstantDirectImageIso V S)
  let cmp := forget.mapIso (properDirectImageExtensionByZeroIso sq (L V.left))
  let a := ((Sheaf.functorH.{0} _ 1).mapIso cmp).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology f (finite_coverLiftNeighborhoods f) (compactAbelianSheaf i (L V.left)) 1)
  exact (Nat.card_congr g.toLinearEquiv.toEquiv).trans ((Nat.card_congr a.toEquiv).trans
    (twoPuncture_constant_card i idx))

omit [Finite S] in
private theorem oddTrace (odd : Odd (Fintype.card I)) :
    finiteCoverModuleDiagonal V (L U) ≫ tr = 𝟙 _ := by
  rw [finiteCoverModuleDiagonal_trace]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change Fintype.card I • b = b
  rw [← Nat.cast_smul_eq_nsmul S]
  obtain ⟨n,h⟩ := odd
  have two : (2:S) = 0 := by exact_mod_cast CharP.cast_eq_zero S 2
  simp [h,two]

include sq in
/-- The compact trace in degree one is an isomorphism when both rational curves have
two punctures and the cover has odd degree. -/
theorem rationalCover_twoPuncture_traceIso (down : Option Unit ≃ punctures K j)
    (up : Option Unit ≃ punctures K i) (odd : Odd (Fintype.card I)) :
    IsIso ((fourierCompactModuleFunctor j S 1).map (tr)) := by
  let F := fourierCompactModuleFunctor j S 1
  let a := F.map (finiteCoverModuleDiagonal V (L U))
  let b := F.map (tr)
  have split : a ≫ b = 𝟙 _ := by
    rw [←F.map_comp,oddTrace V sheet surj enum odd,F.map_id]
  have card := rationalCover_twoPuncture_firstCard (S:=S) j V i f sq up
  have card' := twoPuncture_constant_card (S:=S) j down
  have : Finite (F.obj (P)) := Nat.finite_of_card_ne_zero (card.trans_ne Nat.card_pos.ne')
  have : Finite (F.obj (L U)) := Nat.finite_of_card_ne_zero (card'.trans_ne Nat.card_pos.ne')
  let := Fintype.ofFinite (F.obj (P))
  let := Fintype.ofFinite (F.obj (L U))
  have inj : Function.Injective a := Function.LeftInverse.injective (g:=b) (fun x ↦ ConcreteCategory.congr_hom split x)
  have bij : Function.Bijective a := (Fintype.bijective_iff_injective_and_card a).mpr
    ⟨inj,by simpa only [←Nat.card_eq_fintype_card] using card'.trans card.symm⟩
  have ai : IsIso a := (ConcreteCategory.isIso_iff_bijective a).mpr bij
  have : b = inv a := by rw [←cancel_epi a,split,IsIso.hom_inv_id]
  change IsIso b
  rw [this]
  infer_instance

include sq in
/-- The full augmentation kernel has vanishing first compact cohomology. This also
applies to every direct summand of that sheaf. -/
theorem rationalCover_twoPuncture_augmentation (down : Option Unit ≃ punctures K j)
    (up : Option Unit ≃ punctures K i) (odd : Odd (Fintype.card I)) :
    Subsingleton ((fourierCompactModuleFunctor j S 1).obj (kernel (tr))) := by
  let F := fourierCompactModuleFunctor j S 1
  let t := tr
  let a := finiteCoverModuleDiagonal V (L U)
  have re : a ≫ t = 𝟙 _ := oddTrace V sheet surj enum odd
  let r := kernel.lift t (𝟙 _ - t ≫ a) (by simp [Category.assoc,re])
  have rt : kernel.ι t ≫ r = 𝟙 _ := by
    rw [←cancel_mono (kernel.ι t),Category.assoc,kernel.lift_ι]
    simp
  have : IsIso (F.map t) := rationalCover_twoPuncture_traceIso j V sheet surj enum i f sq down up odd
  have zero : F.map (kernel.ι t) = 0 := by rw [←cancel_mono (F.map t),←F.map_comp,kernel.condition,F.map_zero,zero_comp]
  have idZero : 𝟙 (F.obj (kernel t)) = 0 := by rw [←F.map_id,←rt,F.map_comp,zero,zero_comp]
  exact ⟨fun x y ↦ (ConcreteCategory.congr_hom idZero x).trans (ConcreteCategory.congr_hom idZero y).symm⟩

include sq in
/-- Every direct summand of the augmentation sheaf has zero first compact group. -/
theorem rationalCover_twoPuncture_augmentationSummand (down : Option Unit ≃ punctures K j)
    (up : Option Unit ≃ punctures K i) (odd : Odd (Fintype.card I))
    (A : Sheaf U.smallEtaleTopology M) (summand : Retract A (kernel (tr))) :
    Subsingleton ((fourierCompactModuleFunctor j S 1).obj A) := by
  let F := fourierCompactModuleFunctor j S 1
  have : Subsingleton (F.obj (kernel (tr))) :=
    rationalCover_twoPuncture_augmentation j V sheet surj enum i f sq down up odd
  let r := summand.map F
  exact (Function.LeftInverse.injective (f:=r.i) (g:=r.r) (fun x ↦ ConcreteCategory.congr_hom r.retract x)).subsingleton

include sq in
/-- On every further punctured open, the only degree-one contribution for an augmentation
summand is the rank times the number of newly removed unramified points. -/
theorem rationalCover_augmentation_firstRank_removeUnramified [IrreducibleSpace U]
    {N : Type} [AddCommGroup N] [Module S N] [Finite N]
    {σ : Representation S (EllipticArtinSchreier.GeometricGroup K) N}
    (A : GenericCurveLocalSystem K j σ) (nt : ∃ g, σ g ≠ 1)
    (down : Option Unit ≃ punctures K j) (up : Option Unit ≃ punctures K i)
    (odd : Odd (Fintype.card I)) (summand : Retract A.F (kernel (tr)))
    {U' : Scheme.{0}} (u : U' ⟶ U) [IsOpenImmersion u] {B : Type} [Fintype B]
    (pts : B → (Spec (.of K) ⟶ binaryProjectiveLine K)) [∀ b,IsClosedImmersion (pts b)]
    (distinct : Function.Injective fun b ↦ pts b default)
    (boundary : ∀ x,x ∉ Set.range (u ≫ j) ↔ ∃ b,pts b default = x) :
    finrank S ((fourierCompactModuleFunctor (u ≫ j) S 1).obj
      ((arithmeticPullback u M).obj A.F)) =
      (Finset.univ.filter (fun b ↦ pts b default ∈ Set.range j)).card * finrank S N := by
  have small := rationalCover_twoPuncture_augmentationSummand j V sheet surj enum i f sq down up odd A.F summand
  have zero : finrank S ((fourierCompactModuleFunctor j S 1).obj A.F) = 0 := finrank_zero_of_subsingleton
  simpa only [zero,add_zero] using
    A.firstRank_removeUnramified j u pts distinct boundary nt (A.compactFinite 1)

section Integral
open EllipticArtinSchreier
set_option maxHeartbeats 850000
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {T₀ : Finset (Point (Alg k) 2)}
    {L₀ : E.curveSystem k T₀} {Q : CurveReduction E L₀} (D : DescendedCurveCohomology Q)
    (C : CommonConductorCover Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "Y" => binaryProjectiveLine (Alg k)
local notation "U₀" => (coordinatePuncturedLine (Alg k) T₀).toScheme
variable {N : Type} [AddCommGroup N] [Module (IsLocalRing.ResidueField Q.R) N] [FiniteDimensional (IsLocalRing.ResidueField Q.R) N]
    {σ : Representation (IsLocalRing.ResidueField Q.R) (GeometricGroup (Alg k)) N}
    (A : GenericCurveLocalSystem (Alg k) D.u σ)
    (h : GenericSubquotient (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ) σ)

/-- The actual common-cover GOS rank test on two punctures for a tame factor carried by
the augmentation of an odd rational étale cover with two punctures upstairs. -/
theorem CommonConductorCover.lowerRank_of_twoPuncture_augmentation
    (oddChar : ringChar k ≠ 2)
    (tame : ∀ x : T₀,ArtinSchreierInfinity.lowerGroup (RatFunc (Alg k)) (C.w x) 1 ≤ (C.action h).ker)
    (B : (U₀).Etale) {T : (U₀).Etale} {J : Type} [Fintype J] (s : J → (T ⟶ B))
    (onto : Function.Surjective T.hom) (sheets : enumeratesCoverSheets B s)
    (v : B.left ⟶ Y) [IsOpenImmersion v] (g : Y ⟶ Y) [IsFinite g]
    (cart : IsPullback B.hom v D.u g) (down : Option Unit ≃ punctures (Alg k) D.u)
    (up : Option Unit ≃ punctures (Alg k) v) (odd : Odd (Fintype.card J))
    (summand : Retract A.F (kernel (finiteCoverModuleTrace B s onto sheets
      ((constantSheaf (U₀).smallEtaleTopology (ModuleCat.{0} (κ))).obj (ModuleCat.of (κ) (κ)))))) :
    C.lowerRank D A h := by
  have : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero oddChar)⟩
  have := rationalCover_twoPuncture_augmentationSummand D.u B s onto sheets v g cart down up odd A.F summand
  apply (C.lowerRank_iff_of_tame D h A tame).mpr
  have card : Nat.card (punctures (Alg k) D.u) = 2 := by rw [←Nat.card_congr down,Finite.card_option]; simp
  rw [finrank_zero_of_subsingleton,card]
  norm_num

end Integral
end DimensionGrowth.Fourier
