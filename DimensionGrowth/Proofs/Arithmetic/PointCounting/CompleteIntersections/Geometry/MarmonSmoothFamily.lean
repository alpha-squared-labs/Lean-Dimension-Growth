/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSmoothFrobenius
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonDegreeZero
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLargeFieldSection
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonLinearQuadric
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSeparatedHypersurface
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHypersurfaceInfinity
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonAdicPointTrace
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonGeometricTower
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonMiddleConstructibility
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleConstructibleStalkRank
import Mathlib.NumberTheory.Padics.RingHoms

/-! A single finite-coefficient higher direct image on the integral
coefficient space controls all middle Betti numbers for a multi-degree.
Characteristic two and dimension zero are estimated directly. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Marmon
universe v
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
  moduleCat_hasLimitsOfSize
attribute [local instance] SmoothFrobenius.additive SmoothFrobenius.moduleSpace SmoothFrobenius.finite
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm
variable {n r b : ℕ}
local notation "A" => ParameterRing n r b
local notation "S" => Spec (.of (A))
local notation "site" => familySite n r b
local notation "param" => (site).obj (S) familySite_contains_base
local notation "Λ" => ZMod 2

abbrev middleStalk (ds : Fin r → Fin (b+1)) {k : Type} [Field k] (fs : Fin r → Poly k n) : ModuleCat.{1} Λ :=
  etaleStalk (site) (S) familySite_contains_base (parameterPoint fs)
    ((etaleModulesToSmallEtale (site) (param) Λ).obj (middleDirectImage ds)).obj

def middleStalkRank (ds : Fin r → Fin (b+1)) {k : Type} [Field k] (fs : Fin r → Poly k n) : ℕ :=
  finrank Λ (middleStalk ds fs)

/-- Two geometric fibre identifications for a single integral étale
complex. Reduction to the binary proper stalk is allowed to introduce
torsion classes. -/
structure IntegralMiddle (ds : Fin r → Fin (b+1)) {k : Type} [Field k] [Fintype k]
    (fs : Fin r → Poly k n) {points : ℕ} (H : SmoothFrobenius (Fintype.card k) (n-r-1) points) where
  C : DerivedCategory (ModuleCat.{v} ℤ_[2])
  coherent : StacksDraft.PseudoCoherence.IsPseudoCoherent C
  embedding : ℤ_[2] →+* ℂ
  rational : H.H (n-r-1) ≃ₗ[ℂ] fibreCohomology embedding C (n-r-1 : ℕ)
  binary : fibreCohomology (IsLocalRing.residue ℤ_[2]) C (n-r-1 : ℕ) ≃ₛₗ[
    RingHomClass.toRingHom (PadicInt.residueField (p := 2))] middleStalk ds fs

theorem IntegralMiddle.rank_le {ds : Fin r → Fin (b+1)} {k : Type} [Field k] [Fintype k]
    {fs : Fin r → Poly k n} {points : ℕ} {H : SmoothFrobenius (Fintype.card k) (n-r-1) points}
    (M : IntegralMiddle ds fs H) : finrank ℂ (H.H (n-r-1)) ≤ middleStalkRank ds fs := by
  rw [M.rational.finrank_eq]
  apply (fibreRank_le_residue M.embedding M.C M.coherent _).trans_eq
  let e := PadicInt.residueField (p := 2)
  have eq := lift_rank_eq_of_equiv_equiv e M.binary.toAddEquiv e.bijective M.binary.map_smul'
  simpa only [Module.finrank,Cardinal.toNat_lift,middleStalkRank] using congrArg Cardinal.toNat eq

/-- Identifying the rational cohomology and the binary first level of a
geometric tower suffices to supply the integral comparison in the count. -/
theorem integralMiddle_of_perfectTower {ds : Fin r → Fin (b+1)} {k : Type} [Field k] [Fintype k]
    {fs : Fin r → Poly k n} {points : ℕ} {H : SmoothFrobenius (Fintype.card k) (n-r-1) points}
    (T : Stacks.InverseSystem.PerfectTower.{v} 2) (ι : ℚ_[2] →+* ℂ)
    (rational : H.H (n-r-1) ≃ₗ[ℂ] (ModuleCat.extendScalars.{0,0,v} ι).obj (ModuleCat.of ℚ_[2]
      (ℚ_[2] ⊗[ℤ_[2]] Stacks.InverseSystem.limitCohomology T (n-r-1 : ℕ))))
    (binary : Stacks.InverseSystem.levelCohomology T (n-r-1 : ℕ) 0 ≃ₗ[Λ] middleStalk ds fs) :
    Nonempty (IntegralMiddle.{v} ds fs H) := by
  obtain ⟨C,perfect,compare⟩ := perfectTower_comparedFibres T ι
  obtain ⟨⟨generic⟩,⟨closed⟩⟩ := compare (n-r-1 : ℕ)
  let e := PadicInt.residueField (p := 2)
  let red : fibreCohomology (IsLocalRing.residue ℤ_[2]) C (n-r-1 : ℕ) ≃ₛₗ[RingHomClass.toRingHom e]
      Stacks.InverseSystem.levelCohomology T (n-r-1 : ℕ) 0 :=
    { closed.toLinearEquiv.toAddEquiv with map_smul' := fun a x ↦ closed.toLinearEquiv.map_smul a x }
  exact ⟨⟨C,StacksDraft.Perfect.isPseudoCoherent_of_isPerfect C perfect,_,rational.trans generic.symm.toLinearEquiv,
    red.trans binary⟩⟩

/-- The remaining Frobenius comparison concerns high-dimensional sections
with a rational point over prime fields of characteristic greater than the degree bound. Curves,
quadrics and hypersurfaces separated over the ground field have direct counts. -/
def SmoothFamilyComparison : Prop :=
  ∀ (n r b : ℕ), r < n → 2 < n-r → ∀ ds : Fin r → Fin (b+1),
    (∀ i, 2 ≤ (ds i).val) → 0 < r → ¬(r = 1 ∧ ∀ i, (ds i).val = 2) →
    MiddleConstructible (n := n) ds ∧
    ∀ (k : Type) [Field k] [Fintype k], Fintype.card k = ringChar k → max 2 b < ringChar k →
      ∀ (fs : Fin r → Poly k n) (degrees : ∀ i, 1 ≤ (ds i).val ∧ (fs i).IsHomogeneous (ds i)),
      ¬(r = 1 ∧ ∀ i, AffinelySeparated (fs i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      SmoothOfRelativeDimension (n-r-1) (projectiveProjection k fs (fun i ↦ (ds i).val) (fun i ↦ (degrees i).2)) →
      GeometricallyIntegral (projectiveProjection k fs (fun i ↦ (ds i).val) (fun i ↦ (degrees i).2)) →
      Nonempty (EtaleSections (projectiveProjection k fs (fun i ↦ (ds i).val) (fun i ↦ (degrees i).2))) →
      ∃ H : SmoothFrobenius (Fintype.card k) (n-r-1)
        (Nat.card (EtaleSections (projectiveProjection k fs (fun i ↦ (ds i).val) (fun i ↦ (degrees i).2)))),
        Nonempty (IntegralMiddle.{v} ds fs H)

/-- One bound on the stalks of any prescribed finite collection of
multi-degrees. Only the sheaves in that collection need be constructible. -/
theorem middleStalkRank_uniform_for {I : Type} [Fintype I] (degree : I → Fin r → Fin (b+1))
    (constructible : ∀ i, MiddleConstructible (n := n) (degree i)) :
    ∃ D, ∀ i (k : Type) [Field k] (fs : Fin r → Poly k n), middleStalkRank (degree i) fs ≤ D := by
  have : CompactSpace (param).obj := inferInstanceAs (CompactSpace (S))
  have : QuasiSeparatedSpace (param).obj := inferInstanceAs (QuasiSeparatedSpace (S))
  choose c bound using fun i ↦ EtaleStalkRank.uniform (site) (param) Λ _ (constructible i)
  exact ⟨Finset.univ.sup c,fun i k _ fs ↦
    (bound i (parameterPoint fs)).trans (Finset.le_sup (f := c) (Finset.mem_univ i))⟩

/-- If the middle sheaves are constructible for all multi-degrees with entries
at most `b`, one stalk-rank bound covers every field and coefficient vector. -/
theorem middleStalkRank_uniform
    (constructible : ∀ ds : Fin r → Fin (b+1), MiddleConstructible (n := n) ds) :
    ∃ D, ∀ (ds : Fin r → Fin (b+1)) (k : Type) [Field k] (fs : Fin r → Poly k n), middleStalkRank ds fs ≤ D :=
  middleStalkRank_uniform_for id constructible

private theorem smoothEstimate_withoutLinear (comparison : SmoothFamilyComparison.{v}) :
    ∀ n r b : ℕ, r < n → ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k],
      Fintype.card k = ringChar k → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
      (∀ i, 2 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0 →
      |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
        C * residueSize k^(((n : ℝ)-r-1)/2) := by
  classical
  intro n r b room
  by_cases high : 2 < n-r
  case neg =>
    obtain ⟨C, hC, count⟩ := projectiveEstimate_curveSections n r b room
    refine ⟨C, hC, ?_⟩
    intro k _ _ _ fs ds degrees dim smooth
    simpa only [Nat.cast_zero,add_zero] using count k trivial fs ds
      (fun i ↦ ⟨(by decide : 1 ≤ 2).trans (degrees i).1, (degrees i).2⟩) dim 0 (by omega) smooth
  obtain ⟨U,hU,upper⟩ := projectiveLocus_upper n r b
  let I := {ds : Fin r → Fin (b+1) // (∀ i, 2 ≤ (ds i).val) ∧ 0 < r ∧
    ¬(r = 1 ∧ ∀ i, (ds i).val = 2)}
  obtain ⟨D,bound⟩ := middleStalkRank_uniform_for (n := n) (fun i : I ↦ i.val)
    (fun i ↦ (comparison n r b room high i.val i.property.1 i.property.2.1 i.property.2.2).1)
  obtain ⟨Q,point⟩ := projectivePoint_largeField n r b high
  let P : ℝ := (max (max 2 b) Q : ℕ)
  have pone : 1 ≤ P := by
    dsimp only [P]
    exact_mod_cast ((by decide : 1 ≤ 2).trans (le_max_left 2 b)).trans (le_max_left _ Q)
  let C := (U+n)*P^n + ((D : ℝ)+2) + 2*(b : ℝ)^n
  have baseCost : 0 ≤ (U+n)*P^n := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans pone) _)
  have separatedCost : 0 ≤ 2*(b : ℝ)^n := by positivity
  have cpos : 0 ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) D]
  refine ⟨C,cpos,?_⟩
  intro k _ _ prime fs ds degrees dim smooth
  let q := residueSize k
  let d := n-r-1
  have dsuc : n-r = d+1 := by dsimp only [d]; omega
  have dr : (d : ℝ) = n-(r : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n-r), Nat.cast_sub (by omega), Nat.cast_one]
  rw [← dr,dsuc]
  have qone : 1 ≤ q := by
    change (1:ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have weight := Real.one_le_rpow qone (by positivity : 0 ≤ (d:ℝ)/2)
  by_cases linear : ∀ i, ds i = 1
  · have card := projectiveLinear_count fs (fun i ↦ linear i ▸ (degrees i).2.2) (n-r) dim
    have main : ((projectiveLocus fs).ncard : ℝ) = ∑ j ∈ Finset.range (n-r), q^j := by
      dsimp only [q, residueSize]
      exact_mod_cast card
    rw [←dsuc, main, sub_self, abs_zero]
    exact mul_nonneg cpos (zero_le_one.trans weight)
  by_cases small : ringChar k ≤ max (max 2 b) Q
  · have hq : q ≤ P := by
      dsimp only [q,residueSize,P]
      exact_mod_cast prime.le.trans small
    have scale : q^d ≤ P^n := (pow_le_pow_left₀ (zero_le_one.trans qone) hq _).trans
      (pow_le_pow_right₀ pone (by dsimp only [d]; omega))
    have N := upper k fs ds d (fun i ↦ (degrees i).2) (dimAtMost_of_affineDim_le _ ((dsuc ▸ dim).le))
    have ambient : (∑ j ∈ Finset.range (d+1), q^j) ≤ (n:ℝ)*q^d := by
      calc
        _ ≤ ∑ _j ∈ Finset.range (d+1), q^d := Finset.sum_le_sum fun j hj ↦
          pow_le_pow_right₀ qone (by have := Finset.mem_range.mp hj; omega)
        _ ≤ _ := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : d+1 ≤ n)) (by positivity)
    have hN : |((projectiveLocus fs).ncard : ℝ)| ≤ U*q^d := (abs_of_nonneg (Nat.cast_nonneg _)).le.trans N
    have hm := (abs_sub ((projectiveLocus fs).ncard : ℝ) (∑ j ∈ Finset.range (d+1), q^j)).trans
      (add_le_add hN ((abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ pow_nonneg (zero_le_one.trans qone) j)).le.trans ambient))
    apply hm.trans (le_trans _ (le_mul_of_one_le_right cpos weight))
    calc
      U*q^d+n*q^d = (U+n)*q^d := (add_mul ..).symm
      _ ≤ (U+n)*P^n := mul_le_mul_of_nonneg_left scale (by positivity)
      _ ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) D]
  · have large := (le_max_left (max 2 b) Q).trans_lt (lt_of_not_ge small)
    have fieldLarge : Q < Fintype.card k := prime.symm ▸ (le_max_right (max 2 b) Q).trans_lt (lt_of_not_ge small)
    have odd := ((le_max_left 2 b).trans_lt large).ne'
    by_cases quadric : r = 1 ∧ ∀ i, ds i = 2
    · obtain ⟨rfl, qs⟩ := quadric
      have hom (i : Fin 1) : (fs i).IsHomogeneous 2 := qs i ▸ (degrees i).2.2
      have nz := equation_ne_zero_of_expected room.le fs (fun _ ↦ 2) (fun _ ↦ by decide) hom dim 0
      have count := projectiveQuadric_count (by omega : 0 < n) odd fs hom nz 0 smooth
      have exp : ((n : ℝ)-2+(0 : ℕ))/2 = (d : ℝ)/2 := by push_cast at dr ⊢; linarith
      rw [exp, dsuc] at count
      have two : 2 ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) D]
      exact count.trans (mul_le_mul_of_nonneg_right two (zero_le_one.trans weight))
    by_cases separated : r = 1 ∧ ∀ i, AffinelySeparated (fs i)
    · obtain ⟨rfl,split⟩ := separated
      have pos : 0 < ds 0 := (by decide : 0 < 2).trans_le (degrees 0).1
      have hom (i : Fin 1) : (fs i).IsHomogeneous (ds 0) := Fin.eq_zero i ▸ (degrees 0).2.2
      have nz := equation_ne_zero_of_expected room.le fs (fun _ ↦ ds 0) (fun _ ↦ pos) hom dim 0
      have count := projectiveSeparatedHypersurface_count (by omega : 0 < n) prime fs pos
        (degrees 0).2.1 hom nz (split 0)
      have exp : ((n : ℝ)-2)/2 = (d : ℝ)/2 := by push_cast at dr; linarith
      rw [exp,dsuc] at count
      exact count.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) D])
        (zero_le_one.trans weight))
    let deg (i : Fin r) : Fin (b+1) := ⟨ds i,Nat.lt_succ_of_le (degrees i).2.1⟩
    have nonlinear (i) : 2 ≤ (deg i).val := (degrees i).1
    have pos (i) : 0 < (deg i).val := (by decide : 0 < 2).trans_le (nonlinear i)
    have nonempty : 0 < r := by obtain ⟨i,_⟩ := not_forall.mp linear; exact Nat.zero_lt_of_lt i.isLt
    have sectionPoint : Nonempty (EtaleSections (projectiveProjection k fs ds (fun i ↦ (degrees i).2.2))) := by
      apply (Nat.card_pos_iff.mp ?_).1
      rw [projectiveRationalSections_count fs ds (fun i ↦ (degrees i).2.2)]
      exact (Set.ncard_pos (Set.toFinite _)).mpr (point k fieldLarge fs ds
        (fun i ↦ ⟨(pos i), (degrees i).2⟩) dim smooth)
    obtain ⟨H,⟨integral⟩⟩ := (comparison n r b room high deg nonlinear nonempty quadric).2 k prime large fs
      (fun i ↦ ⟨pos i,(degrees i).2.2⟩) separated dim smooth
      (projectiveProjection_relativeDimension fs ds pos (fun i ↦ (degrees i).2.2) smooth)
      (smoothCompleteIntersection_geometricallyIntegral fs ds pos
        (fun i ↦ (degrees i).2.2) (by omega) dim smooth) sectionPoint
    have cap : (finrank ℂ (H.H d) : ℝ) ≤ (D : ℝ) := by exact_mod_cast integral.rank_le.trans (bound ⟨deg,nonlinear,nonempty,quadric⟩ k fs)
    rw [← projectiveRationalSections_count fs ds (fun i ↦ (degrees i).2.2)]
    exact (H.count Fintype.card_pos).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith) (zero_le_one.trans weight))

/-- The original systems and all their rational hyperplane sections use a
single uniform bound obtained from the finitely many residual dimensions. -/
theorem smoothProjectiveEstimate_of_family (comparison : SmoothFamilyComparison.{v}) : SmoothProjectiveEstimate := by
  classical
  intro n r b room
  let I := {a : Fin (n+1) × Fin (r+1) // a.2.val < a.1.val}
  choose C hC est using fun a : I ↦ smoothEstimate_withoutLinear comparison a.val.1.val a.val.2.val b a.property
  refine ⟨∑ a, C a, Finset.sum_nonneg (fun a _ ↦ hC a), ?_⟩
  intro k _ _ prime fs ds degree dim sing
  obtain ⟨m,l,e,gs,mn,lr,fit,d,deg,N,D,hsing⟩ := reduceToNonlinear n r room fs ds
    (fun i ↦ (degree i).1) (fun i ↦ (degree i).2.2) dim
  let a : I := ⟨(⟨m, by omega⟩, ⟨l, by omega⟩), fit⟩
  have eq : (m : ℝ)-l = n-(r : ℝ) := by
    simpa only [Nat.cast_sub fit.le, Nat.cast_sub room.le] using congrArg (fun i : ℕ ↦ (i : ℝ)) d
  have count := est a k prime gs (ds ∘ e)
    (fun j ↦ ⟨(deg j).1, (degree (e j)).2.1, (deg j).2⟩) D (hsing 0 sing)
  change |((projectiveLocus gs).ncard : ℝ) - ∑ j ∈ Finset.range (m-l), residueSize k^j| ≤
    C a * residueSize k^(((m : ℝ)-l-1)/2) at count
  rw [N,d,eq] at count
  exact count.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_univ a))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem affineCompleteIntersection_of_family (comparison : SmoothFamilyComparison.{v}) : Claim.affineCompleteIntersection := by
  intro n r b room
  by_cases small : n-r ≤ 2
  · obtain ⟨C,bound⟩ := affineCompleteIntersection_curveSections n r b room
    exact ⟨C,fun k _ _ _ fs s deg dim sing hs ↦ bound k fs s deg dim sing hs (by omega)⟩
  by_cases low : r = 0 ∨ b ≤ 1 ∨ (r = 1 ∧ b ≤ 2)
  · exact affineCompleteIntersection_lowDegree n r b room low
  · exact affineCompleteIntersection_of_projective (projectiveEstimate_of_smoothSections
      (smoothProjectiveEstimate_of_family comparison) smoothSectionDensity) n r b room

end DimensionGrowth.Marmon
