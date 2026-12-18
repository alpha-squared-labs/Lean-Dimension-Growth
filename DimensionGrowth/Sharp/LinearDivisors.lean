/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.SurfaceSection
public import DimensionGrowth.Sharp.VertexLine
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneIntersectionHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernarySectionOpen
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

/-! Linear divisors on any geometrically integral hypersurface. A single
ternary slice works simultaneously for all divisors. Its nonvertex points
have bounded multiplicity by the proper intersection with a polar. -/
@[expose] public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

def linearDivisors {k : Type} [Field k] {d : ℕ} (F : Poly k (d+3)) :=
  {U : Submodule k (Vec k (d+3)) | finrank k U = d+1 ∧ ∀ x ∈ U, eval x F = 0}

theorem linearDivisors_through_nonvertex {k : Type} [Field k] [Infinite k] {d δ : ℕ} {F : Poly k (d+3)}
    (hom : F.IsHomogeneous δ) (irr : Irreducible F) (degree : 2≤δ)
    (v : Vec k (d+3)) (nonvertex : polar F v≠0) :
    CardBound {U ∈ linearDivisors F | v∈U} (((δ-1)*δ:ℕ):ℝ) := by
  obtain ⟨r,rfl⟩ : ∃ r,δ=r+1 := ⟨δ-1,by omega⟩
  let I := Ideal.span {F}
  let Q := polar F v
  have dq : Q.IsHomogeneous r := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    exact (show (pderiv i F).IsHomogeneous r from hom.pderiv).C_mul _
  have proper : Q∉I := by
    intro h
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp h) nonvertex
    rw [hom.totalDegree irr.ne_zero,dq.totalDegree nonvertex] at le
    omega
  have deg := section_dimDegree (d:=d) I (projectiveIdeal_of_irreducibleForm hom irr degree)
    (hypersurface_dimDegree hom irr.ne_zero (by omega)) dq proper (by omega)
  obtain ⟨fin,count⟩ := linearComponents_count (I ⊔ Ideal.span {Q}) deg
  have sub : {U∈linearDivisors F | v∈U} ⊆ {U : Submodule k (Vec k (d+3)) | finrank k U=d+1 ∧
      I ⊔ Ideal.span {Q} ≤ vanishingIdeal k (U : Set (Vec k (d+3)))} := by
    rintro U ⟨⟨rank,van⟩,dir⟩
    exact ⟨rank,sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr van))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (polar_vanishes_on_subspace van dir)))⟩
  exact ⟨fin.subset sub,by exact_mod_cast (Set.ncard_le_ncard sub fin).trans count⟩

theorem meetPlane (K : Type) [Field K] [NumberField K] (d : ℕ)
    (P : Submodule K (Vec K (d+3))) (rank : finrank K P = 3) :
    ∃ c ≥ (2:ℝ), ∀ U : Submodule K (Vec K (d+3)), finrank K U = d+1 →
      ∃ p ∈ linearPoints U, p ∈ linearPoints P ∧ p.mulHeight ≤ c * planeHeight U := by
  obtain ⟨A,hA,small⟩ := firstVector K (d+3)
  let D := ((2*(d+3)).factorial:ℝ)^finrank ℚ K
  let C := max 2 (A*D*planeHeight P)
  refine ⟨C,le_max_left ..,?_⟩
  intro U hu
  have dim := Submodule.finrank_sup_add_finrank_inf_eq U P
  have cap : finrank K (U ⊔ P : Submodule K (Vec K (d+3))) ≤ d+3 :=
    (Submodule.finrank_le _).trans_eq (finrank_fin_fun K)
  have nz : U ⊓ P ≠ ⊥ := by
    intro bot
    rw [bot,finrank_bot] at dim
    omega
  obtain ⟨v,hv,nv,bv⟩ := small _ nz
  let p := Projectivization.mk K v nv
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep K v nv
  change (a:K) • v = p.rep at ha
  have mem : p.rep ∈ U ⊓ P := ha ▸ (U ⊓ P : Submodule K _).smul_mem (a:K) hv
  refine ⟨p,mem.1,mem.2,?_⟩
  have JP : 1 ≤ planeHeight U := Height.one_le_mulHeight _
  have one : 1 ≤ C*planeHeight U :=
    one_le_mul_of_one_le_of_one_le ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)) JP
  have bound : A*planeHeight (U ⊓ P) ≤ C*planeHeight U := calc
    _ ≤ A*(planeHeight (U ⊓ P)*planeHeight (U ⊔ P)) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Height.mulHeight_pos _).le (Height.one_le_mulHeight _)) hA.le
    _ ≤ A*(D*(planeHeight U*planeHeight P)) :=
      mul_le_mul_of_nonneg_left (planeHeight_inf_mul_sup U P) hA.le
    _ = A*D*planeHeight P*planeHeight U := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans JP)
  rw [Projectivization.mulHeight_mk]
  exact height_of_integralWidth v one (fun i ↦ ⟨bv.1 i,fun w ↦ (bv.2 i w).trans bound⟩)

def Claim.sharpLinearDivisors : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (d δ : ℕ), 2 ≤ δ →
    ∃ H > (0:ℝ), ∀ F : Poly K (d+3), geoForm δ F → ∀ R ≥ (1:ℝ),
      CardBound {U ∈ linearDivisors F | planeHeight U ≤ R} (H*R^(2/(δ:ℝ)))

theorem Result.sharpLinearDivisors : Claim.sharpLinearDivisors := by
  intro K _ _ d δ hd
  have existsFrames := Result.sharpRetainedFrames K d δ hd 1 one_pos
  rw [Nat.add_comm 3 d] at existsFrames
  obtain ⟨frames,_,_,select⟩ := existsFrames
  let lift (A : Fin 3 → Vec ℤ (d+3)) : Fin 3 → Vec K (d+3) := fun j i ↦ (A j i : K)
  let S := frames.filter (fun A ↦ Function.Injective (ternaryFrameMap (lift A)))
  let L (A : S) := ternaryFrameMap (lift A.val)
  have inj (A : S) : Function.Injective (L A) := (Finset.mem_filter.mp A.property).2
  have rank (A : S) : finrank K (L A).range = 3 :=
    (LinearMap.finrank_range_of_inj (inj A)).trans (finrank_fin_fun K)
  choose c one height using fun A : S ↦ meetPlane K d (L A).range (rank A)
  let D := 2 + ∑ A : S, c A
  have positive (A : S) : 0 ≤ c A := (by norm_num : (0:ℝ) ≤ 2).trans (one A)
  have hdD : 2 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ ↦ positive i))
  have pos := (by norm_num : (0:ℝ)<2).trans_le hdD
  have le (A : S) : c A ≤ D := (Finset.single_le_sum (f := c) (fun j _ ↦ positive j)
    (Finset.mem_univ A)).trans (le_add_of_nonneg_left (by norm_num))
  obtain ⟨a,ha,curves⟩ := SharpSurface.count K (d+3) δ hd
  let N : ℝ := ((δ-1)*δ:ℕ)
  have np : 0 < N := by
    dsimp only [N]
    exact_mod_cast Nat.mul_pos (by omega : 0 < δ-1) (by omega : 0 < δ)
  refine ⟨a*D^(2/(δ:ℝ))*N,by positivity,?_⟩
  intro F geo R hr
  obtain ⟨A,mem,good,_⟩ := select F geo
  let J : S := ⟨A,Finset.mem_filter.mpr ⟨mem,SharpFrame.injectiveOfIntegral F (lift A) good hd⟩⟩
  have sec : geoForm δ (linearPullback (L J) F) := by
    rw [←restricted_eq_linearPullback]
    exact good
  let X := atHeight (hypersurface F ∩ linearPoints (L J).range) (D*R)
  let Y (p : X) := {U ∈ linearDivisors F | p.val.rep ∈ U}
  have per (p : X) : CardBound (Y p) N :=
    linearDivisors_through_nonvertex geo.1 geo.irreducible hd p.val.rep
      (SharpSurface.nonvertex hd sec _ p.property.1.2)
  have rp : 0 < R := by linarith
  have points := curves F geo.1 _ (inj J) sec (D*R) (hdD.trans (le_mul_of_one_le_right pos.le hr))
  have cover : ∀ U ∈ {U ∈ linearDivisors F | planeHeight U ≤ R}, ∃ p : X, U ∈ Y p := by
    rintro U ⟨line,short⟩
    obtain ⟨p,pu,pl,ht⟩ := height J U line.1
    have bound := ht.trans (mul_le_mul (le J) short (Height.mulHeight_pos _).le pos.le)
    exact ⟨⟨p,⟨line.2 _ pu,pl⟩,bound⟩,line,pu⟩
  refine (cardBound_of_set_cover points _ Y cover np.le per).weaken ?_
  rw [Real.mul_rpow pos.le rp.le]
  exact le_of_eq (by ring)

end DimensionGrowth
