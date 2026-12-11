/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonBertiniNormals
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSingularLocus
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarCurveComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-! The Jacobian on the original homogeneous cone and on its
normalized slices. The argument also works when the characteristic
divides one or more of the defining degrees. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Module Algebra
open scoped Classical
namespace DimensionGrowth.Marmon
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ}

/-- When the singular cone is zero-dimensional, every nonzero
geometric solution has independent Jacobian rows. -/
theorem independentRows_off_vertex {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i + 1)) (small : dimAtMost (singularCI fs) 0)
    {x : Vec k n} (on : x ∈ locus fs) (nz : x ≠ 0) : LinearIndependent k (jacobian fs x).row := by
  have nonsing : x ∉ singularCI fs := by
    intro hx
    have line : Set.range (fun a : k ↦ a • x) ⊆ singularCI fs := by
      rintro _ ⟨a,rfl⟩
      rw [← Katz.equations_locus,zeroLocus_span] at hx ⊢
      rintro f hf
      have homogeneous : ∃ j, f.IsHomogeneous j := by
        rcases hf with ⟨i,rfl⟩ | ⟨⟨u,v⟩,rfl⟩
        · exact ⟨_,hom i⟩
        · exact ⟨_,Katz.homogeneous_minor hom u v⟩
      obtain ⟨j,hj⟩ := homogeneous
      change eval (a • x) f = 0
      rw [hj.eval_smul,show eval x f = 0 from hx f hf,mul_zero]
    exact (Set.infinite_range_of_injective (smul_left_injective k nz)) ((fourPolar_finite_of_dimZero _ small).subset line)
  have rank : (jacobian fs x).rank = r := le_antisymm (by simpa using (jacobian fs x).rank_le_card_height)
    (not_lt.mp fun bad ↦ nonsing ⟨on,bad⟩)
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Matrix.finrank_span_range_row,rank,Fintype.card_fin]

def jacobianMinor {K : Type} [Field K] (gs : Fin r → Poly K n) (cols : Fin r ↪ Fin n) : Poly K n :=
  (Matrix.of fun i j ↦ pderiv (cols i) (gs j)).det

/-- Inverting a single maximal Jacobian minor gives a standard smooth chart. -/
theorem jacobianMinor_standardSmooth {K : Type} [Field K] (gs : Fin r → Poly K n) (c : Fin r ↪ Fin n) :
    RingHom.IsStandardSmoothOfRelativeDimension (n-r) (algebraMap K
      (Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range gs)) (jacobianMinor gs c)))) := by
  let I := Ideal.span (Set.range gs)
  let Q := Poly K n ⧸ I
  let j := fun c ↦ Ideal.Quotient.mk I (jacobianMinor gs c)
  let P : PreSubmersivePresentation K Q (Fin n) (Fin r) := .naive (v := gs) c c.injective
  have jac : P.jacobian = j c := by
    have mat : P.jacobiMatrix = Matrix.of fun u v ↦ pderiv (c u) (gs v) :=
      Matrix.ext fun u v ↦ P.jacobiMatrix_apply u v
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,mat]
    rfl
  let L := PreSubmersivePresentation.localizationAway (Localization.Away (j c)) (j c)
  let LP : SubmersivePresentation K (Localization.Away (j c)) (Unit ⊕ Fin n) (Unit ⊕ Fin r) :=
    { L.comp P with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,Algebra.smul_def,
          PreSubmersivePresentation.localizationAway_jacobian,jac]
        exact (IsLocalization.Away.algebraMap_isUnit (j c)).mul (IsLocalization.Away.algebraMap_isUnit (j c)) }
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact LP.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension]; omega)

/-- Independent Jacobian rows at every geometric solution give standard
smooth charts of the expected relative dimension over the original field. -/
theorem quotient_relativeDimension_of_independentRows {K Ω : Type} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (gs : Fin r → Poly K n)
    (full : ∀ x ∈ locus (fun i ↦ MvPolynomial.map (algebraMap K Ω) (gs i)),
      LinearIndependent Ω (jacobian (fun i ↦ MvPolynomial.map (algebraMap K Ω) (gs i)) x).row) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n-r))
      (algebraMap K (Poly K n ⧸ Ideal.span (Set.range gs))) := by
  let I := Ideal.span (Set.range gs)
  let Q := Poly K n ⧸ I
  let minor := jacobianMinor gs
  let S := Set.range gs ∪ Set.range minor
  have empty : zeroLocus Ω (Ideal.span S) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [zeroLocus_span] at hx
    have eval_map (f : Poly K n) : eval x (MvPolynomial.map (algebraMap K Ω) f) = aeval x f :=
      (eval₂_eq_eval_map ..).symm
    let g := fun i ↦ MvPolynomial.map (algebraMap K Ω) (gs i)
    have on : x ∈ locus g := fun i ↦ (eval_map _).trans (hx _ (Or.inl (Set.mem_range_self i)))
    obtain ⟨c,hc⟩ := exists_row_minor (jacobian g x).transpose (full x on)
    have h : (aeval x (minor c) : Ω) = 0 := hx _ (Or.inr (Set.mem_range_self c))
    change (aeval x).toRingHom (Matrix.of fun i j ↦ pderiv (c i) (gs j)).det = 0 at h
    rw [RingHom.map_det] at h
    have eq : (aeval x).toRingHom.mapMatrix (Matrix.of fun i j ↦ pderiv (c i) (gs j)) =
        (jacobian g x).transpose.submatrix c id := by
      ext i j
      change aeval x (pderiv (c i) (gs j)) = eval x (pderiv (c i) (MvPolynomial.map (algebraMap K Ω) (gs j)))
      rw [pderiv_map,eval_map]
    exact hc (eq ▸ h)
  have top : Ideal.span S = ⊤ := Ideal.radical_eq_top.mp (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω),empty,vanishingIdeal_empty])
  let j := fun c ↦ Ideal.Quotient.mk I (minor c)
  have cover : Ideal.span (Set.range j) = ⊤ := by
    have h := congrArg (Ideal.map (Ideal.Quotient.mk I)) top
    rw [show Ideal.span S = I ⊔ Ideal.span (Set.range minor) from Ideal.span_union ..,
      Ideal.map_sup,Ideal.map_quotient_self,bot_sup_eq,Ideal.map_span,← Set.range_comp,Ideal.map_top] at h
    exact h
  apply RingHom.locally_of_exists RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ j cover (fun c ↦ Localization.Away (j c))
  intro c
  rw [← IsScalarTower.algebraMap_eq]
  exact jacobianMinor_standardSmooth gs c

/-- The ordinary smoothness conclusion over an algebraically closed field. -/
theorem quotientSmooth_of_independentRows (gs : Fin r → Poly k n)
    (full : ∀ x ∈ locus gs, LinearIndependent k (jacobian gs x).row) :
    Algebra.Smooth k (Poly k n ⧸ Ideal.span (Set.range gs)) := by
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.smooth_iff_locally_isStandardSmooth.mpr
  have rows : ∀ x ∈ locus (fun i ↦ MvPolynomial.map (algebraMap k k) (gs i)),
      LinearIndependent k (jacobian (fun i ↦ MvPolynomial.map (algebraMap k k) (gs i)) x).row := by
    simpa [MvPolynomial.map_id] using full
  obtain ⟨s,cover,charts⟩ := quotient_relativeDimension_of_independentRows (Ω := k) gs rows
  exact ⟨s,cover,fun t ht ↦ RingHom.IsStandardSmoothOfRelativeDimension.isStandardSmooth _ _ (charts t ht)⟩

omit [IsAlgClosed k] in
/-- Cutting the cone by the equation xⱼ = 1 gives a smooth affine
scheme. Euler's identity places the old rows in the annihilator of x,
while the new coordinate row evaluates to one there. -/
theorem normalizedSlice_independentRows_of_independent {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i + 1)) (j : Fin n)
    (x : Vec k n) (hx : x ∈ locus (Fin.snoc fs (X j - 1)))
    (ind : LinearIndependent k (jacobian fs x).row) :
    LinearIndependent k (jacobian (Fin.snoc fs (X j-1)) x).row := by
  have on : x ∈ locus fs := fun i ↦ by simpa using hx (Fin.castSucc i)
  have one : x j = 1 := by simpa using sub_eq_zero.mp (show x j - 1 = 0 by simpa using hx (Fin.last r))
  let D := dotProductBilin k k x
  have annihilates : Submodule.span k (Set.range (jacobian fs x).row) ≤ LinearMap.ker D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (∑ h, x h * eval x (pderiv h (fs i))) = 0
    simpa only [map_sum,map_mul,eval_X,map_nsmul,on i,nsmul_zero] using congrArg (eval x) (hom i).sum_X_mul_pderiv
  let v : Vec k n := Pi.single j 1
  have outside : v ∉ Submodule.span k (Set.range (jacobian fs x).row) := by
    intro mem
    have h : (∑ i, x i * v i) = 0 := annihilates mem
    simp [v,Pi.single_apply,mul_ite,one] at h
  have rows : (jacobian (Fin.snoc fs (X j - 1)) x).row = Fin.snoc (jacobian fs x).row v := by
    ext i h
    cases i using Fin.lastCases with
    | last => simp [jacobian,v,Pi.single_apply,pderiv_X,eq_comm]
    | cast i => simp [jacobian]
  rw [rows]
  exact ind.finSnoc outside

theorem normalizedSlice_independentRows {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i + 1)) (small : dimAtMost (singularCI fs) 0) (j : Fin n)
    (x : Vec k n) (hx : x ∈ locus (Fin.snoc fs (X j - 1))) :
    LinearIndependent k (jacobian (Fin.snoc fs (X j-1)) x).row := by
  have on : x ∈ locus fs := fun i ↦ by simpa using hx (Fin.castSucc i)
  have one : x j = 1 := by simpa using sub_eq_zero.mp (show x j - 1 = 0 by simpa using hx (Fin.last r))
  have nz : x ≠ 0 := fun z ↦ zero_ne_one (z ▸ one)
  exact normalizedSlice_independentRows_of_independent hom j x hx (independentRows_off_vertex hom small on nz)

theorem normalizedSlice_smooth {fs : Fin r → Poly k n} {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i + 1)) (small : dimAtMost (singularCI fs) 0) (j : Fin n) :
    Algebra.Smooth k (Poly k n ⧸ Ideal.span (Set.range (Fin.snoc fs (X j - 1)))) :=
  quotientSmooth_of_independentRows _ (normalizedSlice_independentRows hom small j)

/-- The normalized slice over an arbitrary field has smooth relative
dimension n-r-1 when its geometric cone is nonsingular off the vertex. -/
theorem normalizedSlice_relativeDimension {K : Type} [Field K] (fs : Fin r → Poly K n) {ds : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (ds i+1)) (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) 0)
    (j : Fin n) : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (n-r-1))
      (algebraMap K (Poly K n ⧸ Ideal.span (Set.range (Fin.snoc fs (X j-1))))) := by
  rw [show n-r-1 = n-(r+1) by omega]
  apply quotient_relativeDimension_of_independentRows (Ω := Alg K)
  have eq : (fun i ↦ MvPolynomial.map (algebraMap K (Alg K)) (Fin.snoc (α := fun _ ↦ Poly K n) fs (X j-1) i)) =
      Fin.snoc (α := fun _ ↦ Poly (Alg K) n) (fun l ↦ geometric (fs l)) (X j - 1) := by
    funext i
    cases i using Fin.lastCases with
    | last => simp
    | cast l => simp [geometric]
  rw [eq]
  exact normalizedSlice_independentRows (fun i ↦ (hom i).map _) small j

end DimensionGrowth.Marmon
