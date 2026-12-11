/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricCounting
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.MainTheorem
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeProductDegree

/-! The uniform quadric point bound over every fixed number field. -/

public noncomputable section
open NumberField MvPolynomial
open scoped BigOperators

namespace DimensionGrowth

private theorem geoForm_scale {K : Type} [Field K] {n d : ℕ} {F : Poly K n}
    (hf : geoForm d F) {s : K} (hs : s ≠ 0) : geoForm d (s • F) := by
  rw [smul_eq_C_mul]
  refine ⟨hf.1.C_mul _, ?_⟩
  change Irreducible (MvPolynomial.map (algebraMap K (Alg K)) (C s*F))
  rw [map_mul, map_C]
  exact (irreducible_isUnit_mul (hs.isUnit.map ((C : Alg K →+* Poly (Alg K) n).comp
    (algebraMap K (Alg K))))).mpr hf.2

/-- Count all integral vectors (including zero) on the affine cone in the
original relative box. The coefficient dichotomy, the exceptional proper
intersection, and the nonzero binary fibres have uniform constants. -/
theorem quadricZeroBox (K : Type) [Field K] [NumberField K] (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Poly K n, geoForm 2 F → ∀ B ≥ (2:ℝ),
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  classical
  obtain ⟨R, reconstruct⟩ := quadricCoefficient_reconstruction K n
  obtain ⟨A,hA,intersect⟩ := intersectionBox_bound K n
  let H := max 1 R
  let t := 2*((n+1).choose 2-1)
  have hH : 1 ≤ H := le_max_left ..
  obtain ⟨e,he,height⟩ := quadricNorm_exponent n t H hH
  let η := ε/(e:ℝ)
  have hη : 0 < η := div_pos hε (Nat.cast_pos.mpr he)
  obtain ⟨L,hL,regular⟩ := quadricRegularBox K n hη
  let C := max H (A+L)
  have hC : 1 ≤ C := hH.trans (le_max_left ..)
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro F hf B hB
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have grow : B^((n:ℝ)-2) ≤ B^((n:ℝ)-2+ε) := Real.rpow_le_rpow_of_exponent_le hB₁ (by linarith)
  rcases reconstruct B hB₁ F hf with small | ⟨s,hs,coeffs⟩
  · exact small.weaken (mul_le_mul ((le_max_right 1 R).trans (le_max_left ..)) grow (by positivity)
      (zero_le_one.trans hC))
  let G := s • F
  have hg : geoForm 2 G := geoForm_scale hf hs
  have same : zeroBox F B = zeroBox G B := by
    ext z
    simp [zeroBox,G,smul_eq_C_mul,hs]
  rw [same]
  have coeffs' : largeCoefficients G (H*B^t) := by
    intro j hj
    obtain ⟨hi,hv⟩ := coeffs j hj
    exact ⟨hi,fun w ↦ (hv w).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  obtain ⟨P⟩ := quadricFrame_exists hg
  obtain ⟨i,j,hdet⟩ := P.pivot
  have hij : i ≠ j := by rintro rfl; exact hdet (sub_self _)
  have hdim : 2 ≤ n := by
    have ne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have := i.isLt
    have := j.isLt
    omega
  let E := P.exceptionalEquation
  obtain ⟨hdE,hproper⟩ := P.exceptional_geometry hg
  have exc := intersect B hB₁ G E hg.2 (hg.1.totalDegree_le.trans (by decide))
    (hdE.trans (by decide)) hproper
  let fs := zeroBox_finite G B hB₁
  let Z := fs.toFinset.filter (fun p ↦ eval p E ≠ 0)
  have hreg (p) (hp : p ∈ Z) : p ∈ zeroBox G B ∧ eval p E ≠ 0 := by
    obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
    exact ⟨fs.mem_toFinset.mp hp,hn⟩
  have hT : 2 ≤ B^e := hB.trans (by simpa using pow_le_pow_right₀ hB₁ he)
  have hd : HouseBound P.disc (B^e) := by
    apply (height K P hg.1 B hB coeffs' (0 : Vec K n) ?_).1
    refine ⟨fun _ ↦ isIntegral_zero, fun i v ↦ ?_⟩
    change v (0:K) ^ Module.finrank ℚ K ≤ B
    rw [map_zero, zero_pow Module.finrank_pos.ne']
    exact hB₀.le
  have hn := regular P hdet B hB₁ (B^e) hT Z (fun p hp ↦
    ⟨(hreg p hp).1,(hreg p hp).2,(height K P hg.1 B hB coeffs' p (hreg p hp).1.1).2⟩) hd
  have hexp : (B^e)^η = B^ε := by
    rw [← Real.rpow_natCast_mul hB₀.le]
    congr 1
    dsimp [η]
    field_simp
  have nsub : ((n-2:ℕ):ℝ) = (n:ℝ)-2 := by rw [Nat.cast_sub hdim, Nat.cast_ofNat]
  rw [hexp, ← Real.rpow_natCast (n := n-2), nsub, mul_assoc, ← Real.rpow_add hB₀] at hn
  have count : (zeroBox G B).ncard = {p ∈ zeroBox G B | eval p E = 0}.ncard + Z.card := by
    have eq : (fs.toFinset.filter (fun p ↦ eval p E = 0) : Set _) =
        {p ∈ zeroBox G B | eval p E = 0} := by ext; simp
    rw [← eq, Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ fs]
    exact (Finset.card_filter_add_card_filter_not (s := fs.toFinset) (fun p ↦ eval p E = 0)).symm
  refine ⟨fs, ?_⟩
  rw [count, Nat.cast_add]
  calc
    _ ≤ A*B^((n:ℝ)-2+ε) + L*B^((n:ℝ)-2+ε) :=
      add_le_add (exc.2.trans (mul_le_mul_of_nonneg_left grow hA.le)) hn
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

/-- The quadric point bound for the number-field relative projective height. -/
theorem quadrics : Claim.quadrics := by
  intro K _ _ n ε hε
  obtain ⟨D,hD,integral⟩ := quadricZeroBox K n hε
  obtain ⟨A,_,balanced⟩ := balancedRepresentative K
  let L := max 1 A
  let e := (n:ℝ)-2+ε
  have hL : 1 ≤ L := le_max_left ..
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  refine ⟨D*L^e,mul_pos hD (Real.rpow_pos_of_pos hL₀ _),?_⟩
  intro F hf B hB
  have hB₀ : 0 ≤ B := by linarith
  choose a ha hbox using balanced n
  let z (p : Point K n) := a p • p.rep
  have nz (p) : z p ≠ 0 := smul_ne_zero (ha p) p.rep_ne_zero
  have project (p) : Projectivization.mk K (z p) (nz p) = p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨a p,rfl⟩).trans p.mk_rep
  have inj : Function.Injective z := by
    intro p q eq
    rw [← project p, ← project q]
    congr 1
  have maps : Set.MapsTo z (atHeight (hypersurface F) B) (zeroBox F (L*B)) := by
    intro p hp
    refine ⟨⟨(hbox p).1, fun i v ↦ ((hbox p).2 i v).trans (mul_le_mul (le_max_right ..)
      hp.2 p.mulHeight_pos.le hL₀.le)⟩, ?_⟩
    rw [show z p = a p • p.rep from rfl,hf.1.eval_smul, show eval p.rep F = 0 from hp.1,mul_zero]
  have cb := integral F hf (L*B) (hB.trans (le_mul_of_one_le_left hB₀ hL))
  refine ⟨atHeight_finite _ _, (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn z maps inj.injOn cb.1)).trans
    (cb.2.trans_eq ?_)⟩
  rw [Real.mul_rpow hL₀.le hB₀, mul_assoc]

/-- The degree-two case of the uniform dimension-growth theorem for integral projective varieties in
arbitrary embeddings. The constant is uniform in the ideal and its dimension. -/
theorem degreeTwoDimensionGrowth (K : Type) [Field K] [NumberField K] (N : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (I : Ideal (Poly K (N+1))) (d : ℕ),
      IsProjectiveIdeal I → DimDegree I d 2 → ∀ B : ℝ, 2 ≤ B →
      CardBound (atHeight (idealPoints I) B) (C*B^((d:ℝ)+ε)) := by
  apply uniform_over_dimensions K N 2 le_rfl ε
  intro d
  apply projectiveBound_of_projection finiteProjection conjugateIntersection K N d.val 2 le_rfl ε hε
  have exp : ((d.val+2:ℕ):ℝ)-2+ε = (d.val:ℝ)+ε := by push_cast; ring
  simpa only [exp] using quadrics K (d.val+2) ε hε

end DimensionGrowth
