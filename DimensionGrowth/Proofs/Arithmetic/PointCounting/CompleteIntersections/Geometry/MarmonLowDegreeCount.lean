/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonProjectiveCount
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.NumberTheory.LegendreSymbol.Complex
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Direct counts for the low-degree cases of Marmon's estimate on the
original finite field. The dimension test at infinity is geometric. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.Marmon
variable {k : Type} [Field k] {n r : ℕ}

private theorem geometricRank (A : Matrix (Fin r) (Fin n) k) :
    (A.map (algebraMap k (Alg k))).rank = A.rank := by
  let φ := algebraMap k (Alg k)
  have minors (d : ℕ) : d ≤ (A.map φ).rank ↔ d ≤ A.rank := by
    rw [flagFrame_rank_iff_minor,flagFrame_rank_iff_minor]
    have eq (u : Fin d ↪ Fin r) (v : Fin d ↪ Fin n) :
        ((A.map φ).submatrix u v).det = φ ((A.submatrix u v).det) := (φ.map_det _).symm
    simp only [eq, map_ne_zero]
  exact le_antisymm ((minors _).mp le_rfl) ((minors _).mpr le_rfl)

private theorem geometricNullity (A : Matrix (Fin r) (Fin n) k) :
    finrank (Alg k) (A.map (algebraMap k (Alg k))).mulVecLin.ker = finrank k A.mulVecLin.ker := by
  have over := (A.map (algebraMap k (Alg k))).mulVecLin.finrank_range_add_finrank_ker
  have base := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,geometricRank,finrank_fin_fun] at over
  rw [finrank_range_mulVecLin,finrank_fin_fun] at base
  omega

/-- An affine system of degree-one equations of the expected geometric
dimension has exactly the main term in every finite characteristic. -/
theorem linearCompleteIntersection_count [Fintype k] (hr : r ≤ n) (fs : Fin r → Poly k n)
    (degree : ∀ i, (fs i).totalDegree = 1)
    (dim : affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r)) :
    (locus fs).ncard = Fintype.card k ^ (n-r) := by
  classical
  choose rows leading using fun i ↦ homogeneous_one (homogeneousComponent_mem 1 (fs i))
  let A : Matrix (Fin r) (Fin n) k := Matrix.of rows
  let b : Vec k r := fun i ↦ -(fs i).coeff 0
  have values (i : Fin r) (x : Vec k n) : eval x (fs i) = (fs i).coeff 0 + (A *ᵥ x) i := by
    have h := congrArg (eval x) (sum_homogeneousComponent (fs i)).symm
    rw [degree i] at h
    simpa [Finset.sum_range_succ, homogeneousComponent_zero, leading, linForm, A, mulVec, dotProduct] using h
  let G := A.map (algebraMap k (Alg k))
  have locusG : locus (fun i ↦ atInfinity (fs i)) = (G.mulVecLin.ker : Set _) := by
    ext x
    change (∀ i, eval x (atInfinity (fs i)) = 0) ↔ G *ᵥ x = 0
    rw [funext_iff]
    simp [atInfinity,degree,leading,geometric,linForm,G,A,mulVec,dotProduct]
  rw [locusG,subspace_affineDim] at dim
  have nullity : finrank k A.mulVecLin.ker = n-r := by
    rw [← geometricNullity A]
    exact_mod_cast dim
  have onto : Function.Surjective A.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have eq := A.mulVecLin.finrank_range_add_finrank_ker
    rw [nullity,finrank_fin_fun] at eq
    rw [finrank_fin_fun]
    omega
  have fibre : locus fs = A.mulVecLin ⁻¹' {b} := by
    ext x
    change (∀ i, eval x (fs i) = 0) ↔ A *ᵥ x = b
    simp only [values,funext_iff,b,add_eq_zero_iff_neg_eq,eq_comm (a := -(fs _).coeff 0)]
  rw [fibre,← Nat.card_coe_set_eq]
  let e := AddMonoidHom.fiberEquivKerOfSurjective (f := A.mulVecLin.toAddMonoidHom) onto b
  change Nat.card (A.mulVecLin.toAddMonoidHom ⁻¹' {b}) = _
  rw [Nat.card_congr e]
  change Nat.card A.mulVecLin.ker = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k) (V := A.mulVecLin.ker), nullity]

/-- The projective solutions of a homogeneous linear system over the original
field are the lines of its kernel. The dimension may be read after base change. -/
theorem projectiveLinear_count [Fintype k] (fs : Fin r → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous 1)
    (d : ℕ) (dim : affineDim (locus (fun i ↦ geometric (fs i))) = ↑d) :
    (projectiveLocus fs).ncard = ∑ j ∈ Finset.range d, Fintype.card k ^ j := by
  classical
  choose rows forms using fun i ↦ homogeneous_one (hom i)
  let A : Matrix (Fin r) (Fin n) k := Matrix.of rows
  let W := A.mulVecLin.ker
  let G := A.map (algebraMap k (Alg k))
  have eqW : locus fs = (W : Set _) := by
    ext x
    change (∀ i, eval x (fs i) = 0) ↔ A *ᵥ x = 0
    rw [funext_iff]
    simp [forms, linForm, A, mulVec, dotProduct]
  have eqG : locus (fun i ↦ geometric (fs i)) = (G.mulVecLin.ker : Set _) := by
    ext x
    change (∀ i, eval x (geometric (fs i)) = 0) ↔ G *ᵥ x = 0
    rw [funext_iff]
    simp [forms, geometric, linForm, G, A, mulVec, dotProduct]
  rw [eqG, subspace_affineDim] at dim
  have rank : finrank k W = d := by
    rw [←geometricNullity A]
    exact_mod_cast dim
  let incl := Projectivization.map W.subtype W.subtype_injective
  have inside (p : Projectivization k W) : incl p ∈ projectiveLocus fs := by
    induction p using Projectivization.ind with
    | h x hx =>
      rw [show incl _ = _ from Projectivization.map_mk W.subtype W.subtype_injective x hx,
        projectiveLocus_mk_iff hom, eqW]
      exact x.property
  let into (p : Projectivization k W) : projectiveLocus fs := ⟨incl p, inside p⟩
  have onto : Function.Surjective into := by
    intro ⟨p,hp⟩
    let x : W := ⟨p.rep, by change p.rep ∈ (W : Set _); rw [← eqW]; exact hp⟩
    have nz : x ≠ 0 := fun h ↦ p.rep_ne_zero (congrArg Subtype.val h)
    exact ⟨Projectivization.mk k x nz, Subtype.ext ((Projectivization.map_mk W.subtype W.subtype_injective x nz).trans p.mk_rep)⟩
  let equiv := Equiv.ofBijective into ⟨fun _ _ h ↦ Projectivization.map_injective W.subtype W.subtype_injective
    (congrArg Subtype.val h),onto⟩
  rw [←Nat.card_coe_set_eq, ← Nat.card_congr equiv, Projectivization.card_of_finrank k W rank, Nat.card_eq_fintype_card]

private theorem quadricPhase_bound [Fintype k] (odd : ringChar k ≠ 2) (F : Poly k n)
    (degree : F.totalDegree = 2) (t : ℕ) (small : dimAtMost (singularCI (fun _ : Fin 1 ↦ atInfinity F)) t)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤ residueSize k ^ (((n : ℝ)+t)/2) := by
  classical
  let Q := homogeneousComponent 2 F
  have hom : Q.IsHomogeneous 2 := homogeneousComponent_mem 2 F
  obtain ⟨A,sym,rows,quadVal⟩ := quadric_gradient hom
  let G := A.map (algebraMap k (Alg k))
  have inf : atInfinity F = geometric Q := by rw [atInfinity,degree]
  have inclusion : (G.mulVecLin.ker : Set _) ⊆ singularCI (fun _ : Fin 1 ↦ atInfinity F) := by
    intro x hx
    have derivatives (j : Fin n) : eval x (pderiv j (geometric Q)) = 0 := by
      rw [geometric,pderiv_map,rows j]
      simpa [G,linForm,mulVec,dotProduct] using congrFun (show G *ᵥ x = 0 from hx) j
    have euler := congrArg (eval x) (hom.map (algebraMap k (Alg k))).sum_X_mul_pderiv
    have hz : (2 : Alg k) * eval x (geometric Q) = 0 := by
      simpa [← show geometric Q = map (algebraMap k (Alg k)) Q from rfl,derivatives,two_nsmul,two_mul] using euler.symm
    have two : (2 : Alg k) ≠ 0 := by simpa only [map_ofNat] using
      (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
    have jac : jacobian (fun _ : Fin 1 ↦ geometric Q) x = 0 := Matrix.ext fun _ j ↦ derivatives j
    rw [inf]
    exact ⟨fun _ ↦ (mul_eq_zero.mp hz).resolve_left two,by rw [jac,rank_zero]; decide⟩
  have geom := affineDim_le_of_dimAtMost (dimAtMost_subset inclusion small)
  rw [subspace_affineDim] at geom
  have kerBound : finrank k A.mulVecLin.ker ≤ t := by
    rw [← geometricNullity A]
    exact_mod_cast geom
  have rank := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
  have h2 := Ring.two_ne_zero odd
  let M := (2 : k)⁻¹ • A
  have rankM : M.rank = A.rank := rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero h2))
  have value (x : Vec k n) : quad M x = eval x Q := by
    change dotProduct x (((2:k)⁻¹ • A).mulVec x) = _
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    change (2:k)⁻¹ * quad A x = _
    rw [quadVal, inv_mul_cancel_left₀ h2]
  obtain ⟨v,lin⟩ := homogeneous_one (homogeneousComponent_mem 1 F)
  have decomp : F = C (F.coeff 0) + linForm v + Q := by
    have h := (sum_homogeneousComponent F).symm
    rw [degree] at h
    simpa [Q,Finset.sum_range_succ,homogeneousComponent_zero,lin] using h
  have phase (x : Vec k n) : eval x F = F.coeff 0 + (quad M x + dot v x) := by
    simpa [dot,linForm,value,add_comm,add_assoc,add_left_comm] using congrArg (eval x) decomp
  have eq : phaseSum ψ Set.univ (fun x ↦ eval x F) =
    ψ (F.coeff 0) * phaseSum ψ Set.univ (fun x ↦ quad M x + dot v x) := by
    simp [phaseSum,phase,AddChar.map_add_eq_mul,Finset.mul_sum]
  rw [eq,norm_mul,AddChar.norm_apply,one_mul]
  have norm := quadratic_rank_radical ψ nt odd M (sym.smul _) v
  by_cases compatible : ∀ x, M *ᵥ x = 0 → dot v x = 0
  · rw [norm.1 compatible,rankM]
    apply Real.rpow_le_rpow_of_exponent_le (by
      change (1 : ℝ) ≤ (Fintype.card k : ℝ)
      exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k)))
    have rankR : (A.rank : ℝ) + finrank k A.mulVecLin.ker = n := by exact_mod_cast rank
    have kerR : (finrank k A.mulVecLin.ker : ℝ) ≤ t := by exact_mod_cast kerBound
    linarith
  · push Not at compatible
    rw [norm.2 compatible,norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Additive orthogonality transfers a uniform estimate on all nontrivial
characters of an affine polynomial to its zero-fibre discrepancy. -/
theorem count_of_phase_bound [Fintype k] (hn : 0 < n) (f : Vec k n → k) (B : ℝ) (pos : 0 ≤ B)
    (bound : ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ‖phaseSum ψ Set.univ f‖ ≤ B) :
    |(({x | f x = 0} : Set _).ncard : ℝ) - residueSize k ^ (n-1)| ≤ B := by
  classical
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex k
  let T (a : k) := ∑ x, ψ (a*f x)
  let S := {x | f x = 0}
  let q := Fintype.card k
  have total : ∑ a, T a = (S.ncard : ℂ) * q := by
    dsimp only [T]
    rw [Finset.sum_comm]
    have test (x : Vec k n) : ∑ a : k, ψ (a*f x) = if f x = 0 then (q : ℂ) else 0 := by
      simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift (f x)
        (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k)
    simp_rw [test]
    rw [← Finset.sum_filter]
    simp [S,Set.ncard_eq_toFinset_card',Set.toFinset_ofPred,q]
  have atZero : T 0 = (q : ℂ)^n := by simp [T,q,Fintype.card_pi]
  let U := (Finset.univ : Finset k).erase 0
  have rest : (q : ℂ) * ((S.ncard : ℂ) - (q : ℂ)^(n-1)) = ∑ a ∈ U, T a := by
    have h := Finset.sum_erase_add (s := Finset.univ) T (Finset.mem_univ (0 : k))
    have qn : (q : ℂ)^n = (q : ℂ)^(n-1) * q := by
      calc
        _ = (q : ℂ)^(n-1+1) := congrArg ((q : ℂ)^·) (by omega)
        _ = _ := pow_succ ..
    rw [total,atZero,qn] at h
    dsimp only [U]
    linear_combination -h
  have est : ‖∑ a ∈ U, T a‖ ≤ (q : ℝ)*B := calc
    _ ≤ ∑ a ∈ U, ‖T a‖ := norm_sum_le ..
    _ ≤ ∑ _a ∈ U, B := Finset.sum_le_sum fun a ha ↦ by
      have nz := (Finset.mem_erase.mp ha).1
      simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.mulShift_apply,mul_comm a,T] using
        bound (ψ.mulShift a) (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive k nz)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ U) pos
  have qp : 0 < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := k)
  rw [← rest,norm_mul,Complex.norm_natCast] at est
  apply (le_of_mul_le_mul_left est qp).trans_eq'
  symm
  change |(S.ncard : ℝ) - (q : ℝ)^(n-1)| = ‖(S.ncard : ℂ) - (q : ℂ)^(n-1)‖
  rw [← Real.norm_eq_abs,← Complex.norm_real]
  push_cast
  rfl

/-- Marmon's affine estimate for one quadratic, with constant one at
every odd prime power, including singular quadrics and arbitrary lower terms. -/
theorem quadraticHypersurface_count [Fintype k] (hn : 0 < n) (odd : ringChar k ≠ 2)
    (F : Poly k n) (degree : F.totalDegree = 2) (t : ℕ)
    (small : dimAtMost (singularCI (fun _ : Fin 1 ↦ atInfinity F)) t) :
    |(({x | eval x F = 0} : Set _).ncard : ℝ) - residueSize k ^ (n-1)| ≤
      residueSize k ^ (((n : ℝ)+t)/2) :=
  count_of_phase_bound hn _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _) (quadricPhase_bound odd F degree t small)

/-- Removing the vertex and dividing by the number of nonzero scalars
saves one power of the field size in a homogeneous hypersurface count. -/
theorem projectiveHypersurface_count_of_cone [Fintype k] (fs : Fin 1 → Poly k n)
    {d : ℕ} (pos : 0 < d) (hom : ∀ i, (fs i).IsHomogeneous d) {B : ℝ} (hB : 0 ≤ B)
    (bound : |(({x | eval x (fs 0) = 0} : Set _).ncard : ℝ) - residueSize k ^ (n-1)| ≤ B * residueSize k) :
    |((projectiveLocus fs).ncard : ℝ) - ∑ i ∈ Finset.range (n-1), residueSize k^i| ≤
      2 * B := by
  let q := residueSize k
  have hq : 2 ≤ q := by
    change (2 : ℝ) ≤ Fintype.card k
    exact_mod_cast (Fintype.one_lt_card (α := k))
  have cone : locus fs = {x | eval x (fs 0) = 0} :=
    Set.ext fun _ ↦ ⟨fun h ↦ h 0, fun h j ↦ Fin.eq_zero j ▸ h⟩
  rw [← cone] at bound
  have origin : 0 ∈ locus fs := fun i ↦ by
    rw [eval_zero]
    exact (hom i).coeff_eq_zero (by simpa using pos.ne)
  have points := homogeneousCone_count fs _ hom origin
  have size : 1 ≤ Fintype.card k := Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have hc := congrArg ((↑) : ℕ → ℝ) points
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub size] at hc
  let N := ((projectiveLocus fs).ncard : ℝ)
  let A := ∑ i ∈ Finset.range (n-1), q^i
  have card : ((locus fs).ncard : ℝ) - q^(n-1) = (N-A)*(q-1) := by
    change ((locus fs).ncard : ℝ) = N*(q-1)+1 at hc
    have series : A*(q-1) = q^(n-1)-1 := geom_sum_mul q (n-1)
    rw [sub_mul, series, hc]
    ring
  change |((locus fs).ncard : ℝ) - q^(n-1)| ≤ B*q at bound
  rw [card, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q-1)] at bound
  apply le_of_mul_le_mul_right (a := q-1) _ (by linarith)
  exact bound.trans (by nlinarith [mul_nonneg hB (by linarith : 0 ≤ q-2)])

/-- The projective quadric estimate in every odd characteristic. The
Jacobian hypothesis bounds the affine singular cone, including its vertex. -/
theorem projectiveQuadric_count [Fintype k] (hn : 0 < n) (odd : ringChar k ≠ 2)
    (fs : Fin 1 → Poly k n) (hom : ∀ i, (fs i).IsHomogeneous 2) (nz : fs 0 ≠ 0)
    (t : ℕ) (small : dimAtMost (singularCI (fun i ↦ geometric (fs i))) t) :
    |((projectiveLocus fs).ncard : ℝ) - ∑ i ∈ Finset.range (n-1), residueSize k^i| ≤
      2 * residueSize k ^ (((n : ℝ)-2+t)/2) := by
  have degree := (hom 0).totalDegree nz
  have top : (fun _ : Fin 1 ↦ atInfinity (fs 0)) = fun j ↦ geometric (fs j) := by
    funext j
    rw [Fin.eq_zero j, atInfinity, degree, homogeneousComponent_eq_self (hom 0)]
  have bound := quadraticHypersurface_count hn odd (fs 0) degree t (top ▸ small)
  apply projectiveHypersurface_count_of_cone fs (by decide : 0 < 2) hom (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rwa [show ((n : ℝ)+t)/2 = (((n : ℝ)-2+t)/2)+1 by ring,
    Real.rpow_add (show 0 < residueSize k from Nat.cast_pos.mpr Fintype.card_pos), Real.rpow_one] at bound

/-- The original MARMON conclusion for any linear system or a single
equation of degree at most two. The prime of characteristic two is
included with the uniform constant chosen before the field. -/
theorem affineCompleteIntersection_lowDegree (n r b : ℕ) (room : r < n)
    (low : r = 0 ∨ b ≤ 1 ∨ (r = 1 ∧ b ≤ 2)) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k], Fintype.card k = ringChar k →
      ∀ (fs : Fin r → Poly k n) (s : ℤ), (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      |((locus fs).ncard : ℝ) - residueSize k ^ (n-r)| ≤
        C * residueSize k ^ (((n : ℝ)-r+2+s)/2) := by
  refine ⟨(2 : ℝ)^n,?_⟩
  intro k _ _ prime fs s degrees dim singular hs
  by_cases linear : ∀ i, (fs i).totalDegree = 1
  · rw [linearCompleteIntersection_count room.le fs linear dim, Nat.cast_pow]
    change |(residueSize k)^(n-r) - (residueSize k)^(n-r)| ≤ _
    rw [sub_self,abs_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨i,nonlinear⟩ := not_forall.mp linear
  have one : r = 1 := low.elim (fun z ↦ by subst r; exact Fin.elim0 i)
    (fun h ↦ h.elim (fun b₁ ↦ False.elim (nonlinear (le_antisymm ((degrees i).2.trans b₁) (degrees i).1))) And.left)
  subst r
  have degree : (fs 0).totalDegree = 2 := by
    have eq : i = 0 := Subsingleton.elim ..
    rw [eq] at nonlinear
    have hi := degrees 0
    rcases low with a|a|⟨_,a⟩ <;> omega
  have constant : fs = fun _ ↦ fs 0 := funext fun j ↦ congrArg fs (Subsingleton.elim j 0)
  have only : locus fs = {x | eval x (fs 0) = 0} := by
    ext x
    exact ⟨fun h ↦ h 0,fun h j ↦ (congrArg (fun i ↦ eval x (fs i)) (Subsingleton.elim j 0)).trans h⟩
  let q := residueSize k
  let H := ((n : ℝ)-1+2+s)/2
  have scale : 1 ≤ q^H := Real.one_le_rpow (by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))) (by
      have lower : (-1 : ℝ) ≤ s := by exact_mod_cast hs
      dsimp only [H]; linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Nat.cast_one]
  change |((locus fs).ncard : ℝ) - q^(n-1)| ≤ (2 : ℝ)^n*q^H
  by_cases two : ringChar k = 2
  · have q₂ : q = 2 := by change (Fintype.card k : ℝ) = 2; exact_mod_cast prime.trans two
    have count : (locus fs).ncard ≤ (Fintype.card k)^n := by
      simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using Set.ncard_le_ncard (Set.subset_univ (locus fs))
    have cap : ((locus fs).ncard : ℝ) ≤ q^n := by
      change ((locus fs).ncard : ℝ) ≤ (Fintype.card k : ℝ)^n
      exact_mod_cast count
    have lower := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show n-1 ≤ n by omega)
    rw [q₂] at cap ⊢
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (q₂ ▸ scale))
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (locus fs).ncard,show (0:ℝ) ≤ 2^(n-1) by positivity]
  · let t := (s+1).toNat
    have ht : (t : ℤ) = s+1 := Int.toNat_of_nonneg (by omega)
    have htR : (t : ℝ) = s+1 := by exact_mod_cast ht
    rw [constant] at singular
    have bound := quadraticHypersurface_count (by omega : 0 < n) two (fs 0) degree t (ht ▸ singular)
    rw [only]
    change |((({x | eval x (fs 0) = 0} : Set _).ncard) : ℝ) - q^(n-1)| ≤ _
    rw [show H = ((n : ℝ)+t)/2 by dsimp only [H]; linarith]
    exact bound.trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (one_le_pow₀ (by norm_num)))

end DimensionGrowth.Marmon
