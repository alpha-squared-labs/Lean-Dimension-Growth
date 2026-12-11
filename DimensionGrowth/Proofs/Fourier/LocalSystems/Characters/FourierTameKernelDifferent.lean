/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameKernelGeometry
public import StacksFrontier.AlgebraicGeometry.Curves.RiemannHurwitzLocal
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Finrank
public import StacksFrontier.AlgebraicGeometry.Curves.SeparableClosedPoint
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.Weighting.FlatLength
public import StacksFrontier.AlgebraicGeometry.Variety.ClosedPointFinrank

/-! The degree of the different at the two punctures, on a smooth proper compactification. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry
open Stacks.DiscreteValuationRing.Ramification Stacks.Discriminant
namespace DimensionGrowth.Fourier
namespace CurveRamification

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
  (pX : X ⟶ Spec (.of K)) (pY : Y ⟶ Spec (.of K))
  [IsCurve K pX] [IsCurve K pY] [Smooth pX] [Smooth pY]
  (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ pY = pX) [IsDominant f] [IsFinite f]

/-- Ramification index of the actual morphism at its point. -/
@[expose] def index (x : X) : ℕ :=
  letI := (f.stalkMap x).hom.toAlgebra
  ramificationIdx (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

/-- The local multiplicity of the actual Kähler different. -/
def differentMultiplicity (x : X) : ℕ :=
  (Module.length (X.presheaf.stalk x)
    (X.presheaf.stalk x ⧸ IdealSheafData.stalk (kaehlerDifferent f) x)).toNat

omit [IsCurve K pY] [Smooth pY] [LocallyOfFiniteType f] [IsDominant f] [IsFinite f] in
include hf in
private theorem residueBijective (x : X) (hx : IsClosed ({x} : Set X)) :
    Function.Bijective (f.residueFieldMap x) := by
  let a := (Scheme.ΓSpecIso (.of K)).inv ≫ pY.appTop ≫ Y.Γevaluation (f x)
  let b := (Scheme.ΓSpecIso (.of K)).inv ≫ pX.appTop ≫ X.Γevaluation x
  have eq : a ≫ f.residueFieldMap x = b := by
    subst pX
    simp only [a,b,Category.assoc,Scheme.Γevaluation_naturality,Scheme.Hom.comp_appTop]
  have surj : Function.Surjective b := (bijective_algebraMap_residueField_of_isClosed pX x hx).2
  refine ⟨(f.residueFieldMap x).hom.injective,?_⟩
  intro t
  obtain ⟨u,hu⟩ := surj t
  exact ⟨a u,(DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) u).trans hu⟩

omit [LocallyOfFiniteType f] [IsFinite f] in
include hf in
/-- Over a closed point, the term of the weighted fibre sum is exactly the ramification index. -/
theorem weightedTerm_eq_index (x : X) (hx : IsClosed ({x} : Set X)) :
    letI := (f.residueFieldMap x).hom.toAlgebra
    flatQuasiFiniteWeight f x * (Field.finSepDegree (Y.residueField (f x)) (X.residueField x) : ℤ) =
      index f x := by
  let := (f.stalkMap x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  obtain ⟨_,_,_,_⟩ := localRings_of_isClosed pX pY f hf hx
  have eq := map_maximalIdeal_eq_maximalIdeal_pow_ramificationIdx (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
  change (IsLocalRing.maximalIdeal _).map (f.stalkMap x).hom = _ at eq
  have hr : Module.finrank (Y.residueField (f x)) (X.residueField x) = 1 :=
    Module.finrank_of_bijective_algebraMap (residueBijective pX pY f hf x hx)
  dsimp only [flatQuasiFiniteWeight]
  rw [eq,IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,ENat.toNat_natCast,mul_assoc,
    mul_comm (Field.finInsepDegree _ _ : ℤ),← Nat.cast_mul,Field.finSepDegree_mul_finInsepDegree,hr]
  simp [index]

omit [IsFinite f] in
include hf in
/-- At a tamely ramified closed point the local different, with the point counted once,
equals the entire fibre multiplicity. -/
theorem differentMultiplicity_add_one_of_tame (x : X) (hx : IsClosed ({x} : Set X))
    (tame : ¬ ringChar (Y.residueField (f x)) ∣ index f x) :
    differentMultiplicity f x + 1 = index f x := by
  let := (f.stalkMap x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  obtain ⟨_,_,_,_⟩ := localRings_of_isClosed pX pY f hf hx
  have sep : Algebra.IsSeparable (Y.residueField (f x)) (X.residueField x) :=
    ⟨fun t ↦ by
      obtain ⟨u,hu⟩ := (residueBijective pX pY f hf x hx).2 t
      exact hu ▸ isSeparable_algebraMap u⟩
  have h := (multiplicity_kaehlerDifferent_eq_iff pX pY f hf hx).mpr ⟨sep,tame⟩
  have pos := one_le_ramificationIdx (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
  unfold differentMultiplicity index
  rw [h,ENat.toNat_natCast]
  omega


include hf in
/-- Sum of the actual ramification indices in a closed fibre, calculated inside any finite
set of closed points containing that fibre. -/
theorem sum_index_fiber [IsProper pX] [IsProper pY]
    (y : Y) (D : Finset X) (closed : ∀ x ∈ D,IsClosed ({x} : Set X))
    (contains : ∀ x, f x = y → x ∈ D) :
    letI := Classical.decEq Y
    (∑ x ∈ D, if f x = y then (index f x : ℤ) else 0) = degreeOver f := by
  classical
  have : IsNormal Y := isNormal_of_isRegular Y (isRegular_of_smooth_over_field pY)
  have hr := isFiniteLocallyFreeOfRank_degreeOver_of_not_constant pX pY f hf
    (not_constant_of_isDominant pX pY f hf)
  have : Stacks.Morphisms.IsFiniteLocallyFreeOfRank f (degreeOver f) := hr
  have : Flat f := ((Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation f).mp
    (Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree f (degreeOver f))).2.1
  have deg := (Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff_forall_finrank_eq f (degreeOver f)).mp hr y
  have H := congrFun (separableDegreeWeightedFiberSum_flatQuasiFiniteWeight f) y
  change separableDegreeWeightedFiberSum f (flatQuasiFiniteWeight f) y = (f.finrank y : ℤ) at H
  rw [deg] at H
  unfold separableDegreeWeightedFiberSum at H
  rw [finsum_eq_sum_of_support_subset (s := D) _ (by
    intro x hx
    by_contra h
    exact hx (ite_eq_right_iff.mpr (fun hxy ↦ (h (contains x hxy)).elim)))] at H
  refine Eq.trans (Finset.sum_congr rfl (fun x hx ↦ ?_)) H
  by_cases hxy : f x = y
  · simp only [hxy, ↓reduceIte]
    exact (weightedTerm_eq_index pX pY f hf x (closed x hx)).symm
  · simp only [hxy, ↓reduceIte]


omit [IsDominant f] [IsFinite f] in
/-- The local different is zero at every point of the étale locus. -/
theorem differentMultiplicity_zero_of_unramified (x : X) (hu : UnramifiedAt f x) :
    differentMultiplicity f x = 0 := by
  have hs := (unramifiedAt_iff_notMem_supp_relativeDifferentials f x).mp hu
  have hd : x ∉ (kaehlerDifferent f).support := fun h ↦ hs ((mem_supp_relativeDifferentials_iff f x).mpr h)
  have hlen : Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ IdealSheafData.stalk (kaehlerDifferent f) x) = 0 := by
    rw [(Stacks.Divisors.stalk_eq_top_iff_notMem_support _ x).mpr hd]
    exact Module.length_eq_zero_iff.mpr (Ideal.Quotient.subsingleton_iff.mpr rfl)
  simp [differentMultiplicity,hlen]

omit [IsDominant f] [IsFinite f] in
include hf in
/-- On a finite set containing all the ramification, the degree of the different is the
unweighted sum of the local multiplicities, since the base field is algebraically closed. -/
theorem differentDegree_eq_sum [IsProper pX] (D : Finset X)
    (closed : ∀ x ∈ D,IsClosed ({x} : Set X)) (away : ∀ x ∉ D,UnramifiedAt f x)
    (hd : Scheme.Hom.relativeDifferentialsMap f pY pX (𝟙 _) (by simpa using hf) ≠ 0) :
    letI : Algebra K Γ((kaehlerDifferent f).subscheme, ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ ((kaehlerDifferent f).subschemeι ≫ pX).appTop).hom.toAlgebra
    Module.finrank K Γ((kaehlerDifferent f).subscheme, ⊤) = ∑ x ∈ D,differentMultiplicity f x := by
  classical
  refine (finrank_sections_kaehlerDifferent_subscheme_eq_finsum_isClosed pX pY f hf hd).trans ?_
  trans ∑ᶠ x : {x : X // IsClosed ({x} : Set X)}, differentMultiplicity f x.val
  · apply finsum_congr
    intro x
    let : Algebra K (X.presheaf.stalk x.val) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ pX.appTop ≫ X.presheaf.germ ⊤ x.val (by simp)).hom.toAlgebra
    have he : Module.finrank K (IsLocalRing.ResidueField (X.presheaf.stalk x.val)) = 1 :=
      Module.finrank_of_bijective_algebraMap (bijective_algebraMap_residueField_of_isClosed pX x.val x.property)
    exact (congrArg ((differentMultiplicity f x.val) * ·) he).trans (Nat.mul_one _)
  · refine (finsum_set_coe_eq_finsum_mem (f := differentMultiplicity f) {x : X | IsClosed ({x} : Set X)}).trans ?_
    refine (finsum_mem_inter_support_eq' (differentMultiplicity f) _ (D : Set X) ?_).trans
      (finsum_mem_finset_eq_sum _ D)
    intro x h
    have hD : x ∈ D := by
      by_contra hh
      exact h (differentMultiplicity_zero_of_unramified f x (away x hh))
    exact ⟨fun _ ↦ hD,fun _ ↦ closed x hD⟩

end CurveRamification

open EtaleCompactSections.ParameterProjectiveLine EllipticArtinSchreier
open Stacks.AlgebraicGeometry.ProjPolyChart CurveRamification
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [IsAlgClosed K] {U V : Scheme.{0}}
    [irr : IrreducibleSpace U] (j : U ⟶ binaryProjectiveLine K) [IsOpenImmersion j]
    (f : V ⟶ U) [IsFinite f] [Etale f] [conn : ConnectedSpace V]
    (C : CoverCompactification K (projToSpecCoeff K 1) j f)

local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K
local instance : IsProper (projToSpecCoeff K 1) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff K 1
local instance : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
local instance : IsCurve K (projToSpecCoeff K 1) := { topologicalKrullDim_eq_one := lineDimension K }

omit irr [IsFinite f] in
include conn in
/-- The different of the compactification is concentrated on the actual
boundary, with the entire local different multiplicity at every point. -/
theorem CoverCompactification.differentDegree_eq_boundarySum :
    CoverCompactification.differentDegree j f C =
      ∑ x ∈ C.finite_compl.toFinset, differentMultiplicity C.fb x := by
  classical
  let D := C.finite_compl.toFinset
  have mem (x : C.Vb) : x ∈ D ↔ x ∉ Set.range C.j := C.finite_compl.mem_toFinset
  have closed (x : C.Vb) (hx : x ∈ D) := C.isClosed_compl x ((mem x).mp hx)
  let O := C.j.opensRange
  let i := C.j.isoOpensRange
  have eq : i.hom ≫ O.ι = C.j := Scheme.Hom.isoOpensRange_hom_ι C.j
  have h : Etale (i.hom ≫ (O.ι ≫ C.fb)) := by rw [←Category.assoc,eq,C.w]; infer_instance
  have het : Etale (O.ι ≫ C.fb) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @Etale) i.hom _).mp h
  have : Nonempty V := @ConnectedSpace.toNonempty V _ conn
  have hO : ∃ T : C.Vb.Opens, Nonempty T ∧ Etale (T.ι ≫ C.fb) :=
    ⟨O,⟨⟨C.j (Classical.arbitrary V),⟨_,rfl⟩⟩⟩,het⟩
  have hd := ((genericallyEtale_tfae C.q (projToSpecCoeff K 1) C.fb C.hq).out 4 1 (by rfl) (by rfl)).mp hO
  have : IsDominant C.fb := by
    obtain ⟨dom,-⟩ := ((genericallyEtale_tfae C.q (projToSpecCoeff K 1) C.fb C.hq).out 4 5 (by rfl) (by rfl)).mp hO
    exact dom
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have away (x : C.Vb) (hx : x ∉ D) : UnramifiedAt C.fb x := by
    have xo : x ∈ O := by
      change x ∈ Set.range C.j
      simpa only [mem,not_not] using hx
    exact unramifiedAt_comp_ι C.fb (W := O) inferInstance ⟨x,xo⟩
  have dsum : CoverCompactification.differentDegree j f C = ∑ x ∈ D,differentMultiplicity C.fb x :=
    differentDegree_eq_sum C.q (projToSpecCoeff K 1) C.fb C.hq D closed away hd
  exact dsum

omit irr in
include conn in
/-- Summing the ramification indices over all marked fibres counts the
degree once for every marked point, without a Galois or tame hypothesis. -/
theorem CoverCompactification.boundaryIndexSum [Finite (punctures K j)] :
    (∑ x ∈ C.finite_compl.toFinset, index C.fb x) =
      Nat.card (punctures K j) * CoverCompactification.coverDegree j f C := by
  classical
  let := Fintype.ofFinite (punctures K j)
  let D := C.finite_compl.toFinset
  have mem (x : C.Vb) : x ∈ D ↔ x ∉ Set.range C.j := C.finite_compl.mem_toFinset
  have closed (x : C.Vb) (hx : x ∈ D) := C.isClosed_compl x ((mem x).mp hx)
  have : IsIntegral C.Vb := C.isCurve.toIsVariety.toIsIntegral
  have : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j f C
  have rangeEq := preimage_opensRange_eq_of_comp_eq K (projToSpecCoeff K 1) j f C.q C.j C.fb C.w C.hq
  have pre (x : C.Vb) : C.fb x ∈ Set.range j ↔ x ∈ Set.range C.j := SetLike.ext_iff.mp rangeEq x
  have fiber (v : punctures K j) :
      (∑ x ∈ D, if C.fb x = v.val then (index C.fb x : ℤ) else 0) = degreeOver C.fb :=
    sum_index_fiber C.q (projToSpecCoeff K 1) C.fb C.hq v.val D closed
      (fun x hx ↦ (mem x).mpr fun on ↦ v.property (hx ▸ (pre x).mpr on))
  have count (x : C.Vb) (hx : x ∈ D) :
      (∑ v : punctures K j, if C.fb x = v.val then (index C.fb x : ℤ) else 0) = index C.fb x := by
    let u : punctures K j := ⟨C.fb x,fun h ↦ (mem x).mp hx ((pre x).mp h)⟩
    have eq (v : punctures K j) : C.fb x = v.val ↔ v = u := ⟨fun h ↦ Subtype.ext h.symm,fun h ↦ h ▸ rfl⟩
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ ↦ fiber v)
  rw [Finset.sum_comm] at total
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at total
  have val := (Finset.sum_congr rfl count).symm.trans total
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast val

omit irr in
include conn in
/-- With tame indices the degree of the different plus the boundary
cardinality is the degree times the number of punctures, in every rank. -/
theorem CoverCompactification.differentDegree_add_boundary_allTame [Finite (punctures K j)]
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣ index C.fb x) :
    CoverCompactification.differentDegree j f C + Nat.card {x : C.Vb // x ∉ Set.range C.j} =
      Nat.card (punctures K j) * CoverCompactification.coverDegree j f C := by
  classical
  let D := C.finite_compl.toFinset
  have mem (x : C.Vb) : x ∈ D ↔ x ∉ Set.range C.j := C.finite_compl.mem_toFinset
  have dcard : Nat.card {x : C.Vb // x ∉ Set.range C.j} = D.card := by
    rw [← Set.ncard_eq_toFinset_card _ C.finite_compl]
    exact Nat.card_coe_set_eq ((Set.range C.j)ᶜ)
  have : IsDominant C.fb := CoverCompactification.dominant_of_etale_cover j f C
  rw [CoverCompactification.differentDegree_eq_boundarySum j f C,dcard,← CoverCompactification.boundaryIndexSum j f C]
  have hc : ∑ _x ∈ D, (1 : ℕ) = D.card := by simp
  rw [←hc,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x hx ↦ differentMultiplicity_add_one_of_tame C.q (projToSpecCoeff K 1)
    C.fb C.hq x (C.isClosed_compl x ((mem x).mp hx)) (tame x ((mem x).mp hx))

omit irr in
include conn in
/-- For a finite étale cover of a projective line with two punctures, tame ramification
of the smooth compactification at each missing point gives the exact degree of its different. -/
theorem CoverCompactification.differentDegree_add_boundary_of_tame
    (down : Option Unit ≃ punctures K j)
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣
      CurveRamification.index C.fb x) :
    CoverCompactification.differentDegree j f C + Nat.card {x : C.Vb // x ∉ Set.range C.j} =
      2 * CoverCompactification.coverDegree j f C := by
  have : Finite (punctures K j) := Finite.of_equiv _ down
  have h := CoverCompactification.differentDegree_add_boundary_allTame j f C tame
  rwa [← Nat.card_congr down, Nat.card_eq_fintype_card (α := Option Unit),show Fintype.card (Option Unit) = 2 by decide] at h

/-- Local tameness gives the rational cartesian two-puncture compactification, with no
assumption on the genus, the different, or the number of missing points upstairs. -/
theorem CoverCompactification.rationalTwoPunctureModel_of_tame
    (down : Option Unit ≃ punctures K j)
    (tame : ∀ x : C.Vb,x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣
      CurveRamification.index C.fb x) :
    ∃ (i : V ⟶ binaryProjectiveLine K) (_ : IsOpenImmersion i)
      (φ : binaryProjectiveLine K ⟶ binaryProjectiveLine K) (_ : IsFinite φ),
      IsPullback f i j φ ∧ Nonempty (Option Unit ≃ punctures K i) :=
  CoverCompactification.rationalTwoPunctureModel_of_differentDegree j f C down
    (CoverCompactification.differentDegree_add_boundary_of_tame j f C down tame).le


local instance : ConnectedSpace U := @IrreducibleSpace.connectedSpace U _ irr

/-- A two-puncture residual local system has a rational two-puncture kernel compactification
as soon as the ramification index of its actual kernel cover at each boundary point is
prime to the residue characteristic. -/
theorem GenericCurveLocalSystem.rationalTwoPunctureKernel_of_tame
    {S M : Type} [Field S] [Finite S] [CharP S 2] [AddCommGroup M] [Module S M]
    {ρ : Representation S (GeometricGroup K) M} (A : GenericCurveLocalSystem K j ρ)
    (down : Option Unit ≃ punctures K j)
    (tame : ∀ (Y : FiniteEtaleOver U) (y : (finiteEtaleFiberFunctor (curveGeometricGenericPoint K j)).obj Y),
      PreGaloisCategory.IsGalois Y →
      (∀ g : GeometricGroup K,curveGenericMonodromy K j g • y = y ↔ ρ g = 1) →
      ∀ (C : CoverCompactification K (projToSpecCoeff K 1) j Y.hom) (x : C.Vb),
        x ∉ Set.range C.j → ¬ ringChar ((binaryProjectiveLine K).residueField (C.fb x)) ∣
          CurveRamification.index C.fb x) : A.RationalTwoPunctureKernel := by
  intro Y y gal hy
  have hyconn : ConnectedSpace Y.left := connectedSpace_left_of_isConnected Y inferInstance
  have : ConnectedSpace ((𝟭 Scheme).obj Y.left) := hyconn
  obtain ⟨C⟩ := nonempty_puncturedLine_coverCompactification j Y
  exact CoverCompactification.rationalTwoPunctureModel_of_tame j Y.hom C down (tame Y y gal hy C)

end DimensionGrowth.Fourier
