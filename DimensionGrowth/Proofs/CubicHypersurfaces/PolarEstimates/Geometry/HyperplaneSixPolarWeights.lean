/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoSpanRestriction
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilCommonRadical
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! The six effective variables in the hyperplane-span case. Every
nonzero polar vanishing on the spanning irreducible singular set has
rank at least three. The two heaviest axes also form a pencil, which
cannot be nonsingular modulo a fixed three-dimensional radical at
every projective parameter. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem sixPolar_minimumRank {k : Type} [Field k] [CharZero k] {G : Poly k 6}
    (hom : G.IsHomogeneous 3) (eff : effective G=6) {Z : Set (Vec k 6)}
    (prime : (vanishingIdeal k Z).IsPrime) (span : Submodule.span k Z=⊤) (sing : Z⊆singularCone G)
    (v : Vec k 6) (nv : v≠0) : 3≤(hessian G v).rank := by
  have ind : LinearIndependent k (fun i ↦ pderiv i G) := linearIndependent_iff_card_eq_finrank_span.mpr
    (by simpa only [Fintype.card_fin,Set.finrank,effective] using eff.symm)
  have pol : polar G v≠0 := fun zero ↦ nv (funext (Fintype.linearIndependent_iff.mp ind v zero))
  have diag (x : Vec k 6) : quad (hessian G v) x=2*eval x (polar G v) := by
    rw [←cubicHessianMap_apply hom]
    exact (quadricHessian_spec (cubicPolar_homogeneous hom v)).2.2 x
  apply spanningQuadric_matrixRank prime span _ (hessian_isSymm G v)
  · intro x hx
    rw [diag,eval_polar_eq_dot_gradient,show gradientAt G x=0 from funext (sing hx).2]
    simp [dot]
  · by_contra! van
    apply pol
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using (mul_eq_zero.mp ((diag x).symm.trans (van x))).resolve_left (by norm_num)

private theorem sixPolar_matching (a b : Fin 3 → Fin 6) (A : Function.Injective a) (B : Function.Injective b) :
    (∃ i, 1≤a i ∧ 1≤b i) ∧ ∃ i,2≤a i := by
  have aa := A.ne (by decide : (0:Fin 3)≠1)
  have ab := A.ne (by decide : (0:Fin 3)≠2)
  have ac := A.ne (by decide : (1:Fin 3)≠2)
  have ba := B.ne (by decide : (0:Fin 3)≠1)
  have bb := B.ne (by decide : (0:Fin 3)≠2)
  have bc := B.ne (by decide : (1:Fin 3)≠2)
  constructor
  · by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    omega
  · by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    omega

/-- The width weights of the six-variable cubic singular on a spanning
prime set have total at most 9/4. Both the weights and the polars
refer to the same original coordinates of this effective equation. -/
theorem hyperplaneSixPolar_weightSum {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {G : Poly k 6}
    {w : Vec ℝ 6} (hom : G.IsHomogeneous 3) (eff : effective G=6) {Z : Set (Vec k 6)}
    (prime : (vanishingIdeal k Z).IsPrime) (span : Submodule.span k Z=⊤) (sing : Z⊆singularCone G)
    (weights : normalWeights G w) : (∑ i,w i)≤9/4 := by
  classical
  let σ := Tuple.sort w
  let u := w ∘ σ
  let e (i : Fin 6) : Vec k 6 := Pi.single (σ i) 1
  have sorted : Monotone u := Tuple.monotone_sort w
  have axis (j : Fin 6) : supportedAtWeight w (u j) (e j) := by
    intro i nz
    by_contra! lt
    exact nz (Pi.single_eq_of_ne (show i≠σ j from fun eq ↦ lt_irrefl _ (eq ▸ lt)) _)
  have axisNz (j : Fin 6) : e j≠0 := fun eq ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun eq (σ j))
  have lower := sixPolar_minimumRank hom eff prime span sing
  have price (x : Vec k 6) {t : ℝ} (sx : supportedAtWeight w t x) (i j : Fin 6)
      (hit : hessian G x (σ i) (σ j)≠0) : t+u i+u j≤1 := by
    apply cubicMixedPolar_weight weights sx (axis i) (axis j)
    rw [cubicMixedPolar_hessian hom]
    simpa only [e,single_one_dotProduct,mulVec_single_one,Matrix.col_apply] using hit
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor (hessian G (e 5)) 3).mp (lower _ (axisNz 5))
  rw [Matrix.det_apply] at minor
  obtain ⟨τ,_,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero minor
  have prod : (∏ i,hessian G (e 5) (p (τ i)) (q i))≠0 := fun zero ↦
    term (by simp only [Matrix.submatrix_apply,zero,smul_zero])
  let a := σ.symm ∘ p ∘ τ
  let b := σ.symm ∘ q
  have paid (i : Fin 3) : u 5+u (a i)+u (b i)≤1 := by
    apply price _ (axis 5)
    simpa only [a,b,Function.comp_apply,Equiv.apply_symm_apply] using Finset.prod_ne_zero_iff.mp prod i (Finset.mem_univ _)
  obtain ⟨⟨l,la,lb⟩,⟨m,ma⟩⟩ := sixPolar_matching a b
    (σ.symm.injective.comp (p.injective.comp τ.injective)) (σ.symm.injective.comp q.injective)
  have outer : 2*u 1+u 5≤1 := by linarith [sorted la,sorted lb,paid l]
  have middle : u 0+u 2+u 5≤1 := by linarith [sorted ma,sorted (Fin.zero_le (b m)),paid m]
  have pencil : u 0+u 3+u 4≤1 := by
    by_contra! expensive
    let P : Pencil k 6 := ⟨hessian G (e 4),hessian G (e 5),hessian_isSymm ..,hessian_isSymm ..,0,
      fun _ ↦ isHomogeneous_zero _ _ _,0,isHomogeneous_zero _ _ _⟩
    let d (s : Vec k 2) := s 0 • e 4+s 1 • e 5
    have form (s : Vec k 2) : P.matrix s=hessian G (d s) := by
      rw [←cubicHessianMap_apply hom]
      change _=cubicHessianMap G (s 0 • e 4+s 1 • e 5)
      rw [map_add,map_smul,map_smul,cubicHessianMap_apply hom,cubicHessianMap_apply hom]
      rfl
    have neq : σ 4≠σ 5 := σ.injective.ne (by decide)
    have nonzero (s : Vec k 2) (ns : s≠0) : d s≠0 := by
      intro zero
      apply ns
      funext i
      fin_cases i
      · simpa [d,e,Pi.single_apply,neq,neq.symm] using congrFun zero (σ 4)
      · simpa [d,e,Pi.single_apply,neq,neq.symm] using congrFun zero (σ 5)
    have minRank : P.minRank 3 := fun s ns ↦ form s ▸ lower (d s) (nonzero s ns)
    have support (s : Vec k 2) : supportedAtWeight w (u 4) (d s) := by
      intro i ni
      by_contra! low
      have n4 : i≠σ 4 := fun eq ↦ lt_irrefl _ (eq ▸ low)
      have n5 : i≠σ 5 := fun eq ↦ (not_lt_of_ge (sorted (by decide : (4:Fin 6)≤5)))
        (show w (σ 5)<u 4 by rwa [←eq])
      exact ni (by simp [d,e,n4,n5])
    let tail (i : Fin 3) := Fin.natAdd 3 i
    let W := Submodule.span k (Set.range (e ∘ tail))
    have dim : finrank k W=3 := by
      have ind := (Pi.basisFun k (Fin 6)).linearIndependent.comp (σ ∘ tail)
        (σ.injective.comp (Fin.natAdd_injective 3 3))
      have same : e ∘ tail=(Pi.basisFun k (Fin 6) : Fin 6 → Vec k 6) ∘ (σ ∘ tail) :=
        funext (fun i ↦ (Pi.basisFun_apply k (Fin 6) (σ (tail i))).symm)
      change finrank k (Submodule.span k (Set.range (e ∘ tail)))=3
      rw [same,finrank_span_eq_card ind,Fintype.card_fin]
    have kernel (s : Vec k 2) : W≤(P.matrix s).mulVecLin.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change P.matrix s *ᵥ e (tail j)=0
      rw [form]
      funext i
      change ((hessian G (d s))*ᵥ Pi.single (σ (tail j)) 1) i=0
      rw [mulVec_single_one]
      change hessian G (d s) i (σ (tail j))=0
      by_contra nz
      have hit := price _ (support s) (σ.symm i) (tail j) (by simpa only [Equiv.apply_symm_apply] using nz)
      have tailBound : u 3≤u (tail j) := sorted (show (3:Fin 6)≤Fin.natAdd 3 j by change 3≤3+j.val; omega)
      linarith [sorted (Fin.zero_le (σ.symm i))]
    have rankNull (s : Vec k 2) : (P.matrix s).rank+finrank k (P.matrix s).mulVecLin.ker=6 := by
      rw [←Matrix.finrank_range_mulVecLin,LinearMap.finrank_range_add_finrank_ker,finrank_fin_fun]
    have cap (s : Vec k 2) : (P.matrix s).rank≤3 := by
      have cut : 3≤finrank k (P.matrix s).mulVecLin.ker := dim.symm.le.trans (Submodule.finrank_mono (kernel s))
      have both := (Nat.add_le_add_left cut (P.matrix s).rank).trans_eq (rankNull s)
      omega
    let s : Vec k 2 := ![1,0]
    have ns : s≠0 := fun eq ↦ one_ne_zero (congrFun eq 0)
    have eq : W=(P.matrix s).mulVecLin.ker := by
      apply Submodule.eq_of_le_of_finrank_le (kernel s)
      rw [dim]
      have both := (Nat.add_le_add_right (minRank s ns) (finrank k (P.matrix s).mulVecLin.ker)).trans_eq (rankNull s)
      exact Nat.le_of_add_le_add_left (show 3+finrank k (P.matrix s).mulVecLin.ker≤3+3 from both)
    have regular : P.regularModRadical := ⟨s,ns,fun x ↦ ⟨fun hx t ↦ kernel t (eq.symm ▸ hx),fun all ↦ all s⟩⟩
    obtain ⟨t,_,_,high,_⟩ := P.regularModRadical_rankDrop (by decide) minRank regular
    exact (cap t).not_gt high
  have total : ∑ i,w i=u 0+u 1+u 2+u 3+u 4+u 5 := by
    rw [←Equiv.sum_comp σ w]
    simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add]
    rfl
  rw [total]
  have nonneg : 0≤u 0 := (weights.1 _).1
  linarith [sorted (by decide : (2:Fin 6)≤3),sorted (by decide : (3:Fin 6)≤4)]

end DimensionGrowth
