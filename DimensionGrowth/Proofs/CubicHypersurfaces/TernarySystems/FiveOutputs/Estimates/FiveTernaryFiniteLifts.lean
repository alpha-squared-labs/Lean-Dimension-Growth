/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryProjectionCentre
public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Veronese.TernaryVeroneseScalarBound
import Mathlib.LinearAlgebra.Matrix.Polynomial

/-! Finite frequency lifts for a projection of the ternary Veronese
square. A nonzero polynomial vanishing on all attainable lifts gives
both an exact disintegration and the resulting scalar estimate.
The centre may be split or nonsplit, and its matrix may be singular. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A scalar equation in the parameter on a frequency line cuts all
attainable lifts down to at most its degree. The condition on the
endpoints may depend on the displacement. -/
theorem fiveTernary_polynomialLifts [Fintype k] (L : Vec k 6 →ₗ[k] Vec k 5)
    (c u : Vec k 6) (ker : L.ker=k ∙ c) (p : Vec k 3) (P : Polynomial k) (nz : P≠0)
    (vanish : ∀ (b r : k) (x : Vec k 3) (s : k),
      -(b • sixTernarySquare x+r • sixTernarySquare (x+p))=u+s • c → P.eval s=0) :
    ∃ E : Finset (Vec k 6), E.card≤P.natDegree ∧ (∀ y∈E,L y=L u) ∧
      ∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
        L z=L u → z∈E := by
  let lift (s : k) := u+s • c
  have hc : L c=0 := (show c∈L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  refine ⟨P.roots.toFinset.image lift,Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans P.card_roots'),?_,?_⟩
  · intro y hy
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hy
    simp [lift,hc]
  · intro b r x z eq
    have diff : z-u∈k ∙ c := ker ▸ (show z-u∈L.ker by rw [LinearMap.mem_ker,map_sub,eq,sub_self])
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp diff
    have eqLift : z=u+s • c := by rw [hs]; abel
    exact Finset.mem_image.mpr ⟨s,Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots nz).mpr (vanish b r x s eqLift)),eqLift.symm⟩

/-- The determinant polynomial in the rational affine-line parameter. -/
@[expose] def ternaryPencilDet (u c : Vec k 6) : Polynomial k :=
  ((Polynomial.X : Polynomial k) • (sixTernarySymmetric c).map Polynomial.C+
    (sixTernarySymmetric u).map Polynomial.C).det

theorem ternaryPencilDet_eval (u c : Vec k 6) (s : k) :
    (ternaryPencilDet u c).eval s=(sixTernarySymmetric (u+s • c)).det := by
  change Polynomial.evalRingHom s _=_
  rw [ternaryPencilDet,RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval s (Polynomial.X*Polynomial.C (sixTernarySymmetric c i j)+
    Polynomial.C (sixTernarySymmetric u i j))=_
  simp [add_comm]
  exact mul_comm .. 

/-- A proper intersection with the cubic determinant hypersurface gives
at most three rational lifts. This also applies to a rank-two centre. -/
theorem fiveTernary_regularPencil_lifts [Fintype k] (L : Vec k 6 →ₗ[k] Vec k 5)
    (c u : Vec k 6) (ker : L.ker=k ∙ c) (p : Vec k 3) (proper : ternaryPencilDet u c≠0) :
    ∃ E : Finset (Vec k 6), E.card≤3 ∧ (∀ y∈E,L y=L u) ∧
      ∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
        L z=L u → z∈E := by
  have deg : (ternaryPencilDet u c).natDegree≤3 :=
    (Polynomial.natDegree_det_X_add_C_le _ _).trans_eq (Fintype.card_fin 3)
  obtain ⟨E,card,read,cover⟩ := fiveTernary_polynomialLifts L c u ker p _ proper (by
    intro b r x s eq
    rw [ternaryPencilDet_eval,←eq,map_neg,map_add,map_smul,map_smul,
      sixTernarySymmetric_square,sixTernarySymmetric_square]
    set y := x+p
    have entry (i j : Fin 3) : (-(b • vecMulVec x x+r • vecMulVec y y)) i j=
        -(b*(x i*x j)+r*(y i*y j)) := rfl
    simp only [det_fin_three,entry]
    ring)
  exact ⟨E,card.trans deg,read,cover⟩

/-- Exact disintegration through any finite set containing the attainable
lifts. The weight can contain arbitrary additional rational endpoint masks. -/
theorem fiveTernary_finiteLifts_splitSum [Fintype k] (H : NormalForms k 3 5)
    (L : Vec k 6 →ₗ[k] Vec k 5) (values : ∀ x,L (sixTernarySquare x)=H.mapValue x)
    (p : Vec k 3) (v : Vec k 5) (E : Finset (Vec k 6)) (read : ∀ y∈E,L y=v)
    (cover : ∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
      L z=v → z∈E) (g : k → k → Vec k 3 → ℂ) :
    (∑ b : k,∑ r : k,∑ x : Vec k 3,if b • H.mapValue x+r • H.mapValue (x+p)= -v then g b r x else 0)=
      ∑ y∈E,∑ b : k,∑ r : k,∑ x : Vec k 3,if b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y
        then g b r x else 0 := by
  have point (b r : k) (x : Vec k 3) :
      (if b • H.mapValue x+r • H.mapValue (x+p)= -v then g b r x else 0)=
        ∑ y∈E,if b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y then g b r x else 0 := by
    let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
    have projected : L z= -(b • H.mapValue x+r • H.mapValue (x+p)) := by simp [z,values]
    have projectedEq : b • H.mapValue x+r • H.mapValue (x+p)= -v ↔ L z=v := by rw [projected,neg_eq_iff_eq_neg]
    have liftedEq (y : Vec k 6) : b • sixTernarySquare x+r • sixTernarySquare (x+p)= -y ↔ z=y := neg_eq_iff_eq_neg.symm
    simp only [projectedEq,liftedEq,Finset.sum_ite_eq]
    by_cases h : L z=v
    · rw [ite_eq_left h,ite_eq_left (cover b r x h)]
    · rw [ite_eq_right h,ite_eq_right (fun hz ↦ h (read z hz))]
  simp_rw [point]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2;intro b
    rw [Finset.sum_comm]
    arg 2;intro r
    rw [Finset.sum_comm]

/-- The five-coordinate sum has the complete six-coordinate bound times
the number of covering lifts, uniformly over the actual finite field. -/
theorem fiveTernary_finiteLifts_scalarBound :
    ∃ A : ℝ,0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (H : NormalForms k 3 5)
      (L : Vec k 6 →ₗ[k] Vec k 5), (∀ x,L (sixTernarySquare x)=H.mapValue x) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (c : Vec k 5) (p : Vec k 3) (v : Vec k 5) (w : Vec k 3)
      (E : Finset (Vec k 6)), (∀ y∈E,L y=v) →
      (∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
        L z=v → z∈E) → (dot c (H.mapValue p)+eval p H.residual≠0 ∨ dot c v+dot w p≠0) →
      ‖ternaryScalarFibreSum ψ H.mapValue H.residual c p v w‖≤E.card*(A*residueSize k) := by
  obtain ⟨A,pos,six⟩ := sixTernary_completeFibre_bound
  refine ⟨A,pos,?_⟩
  intro k _ _ _ H L values ψ nt c p v w E read cover off
  let P := (dotProductEquiv k (Fin 5) c).comp L
  let c' := (dotProductEquiv k (Fin 6)).symm P
  have paired (y) : dot c' y=dot c (L y) :=
    congrArg (fun t : Module.Dual k (Vec k 6) ↦ t y) ((dotProductEquiv k (Fin 6)).apply_symm_apply P)
  let g (b r : k) (x : Vec k 3) : ℂ := if b*r*(b+r)≠0 then
    ψ (b*eval x H.residual+r*(dot c (H.mapValue (x+p))+eval (x+p) H.residual)+dot w x) else 0
  have flip (a b : Prop) [Decidable a] [Decidable b] (s : ℂ) :
       (if a ∧ b then s else 0)=(if b then if a then s else 0 else 0) := by
    by_cases ha:a <;> by_cases hb:b <;> simp [ha,hb]
  have eq : ternaryScalarFibreSum ψ H.mapValue H.residual c p v w=
      ∑ y∈E,ternaryScalarFibreSum ψ sixTernarySquare H.residual c' p y w := by
    simpa only [ternaryScalarFibreSum,flip,paired,values,g] using
      fiveTernary_finiteLifts_splitSum H L values p v E read cover g
  rw [eq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _y∈E,A*residueSize k := Finset.sum_le_sum (fun y hy ↦
      six k H.residual H.cubic ψ nt c' p y w (by simpa only [paired,values,read y hy] using off))
    _ = _ := by simp [nsmul_eq_mul]

/-- On any proper determinant pencil the five-output bound is O(q)
with an absolute constant. -/
theorem fiveTernary_regularPencil_scalarBound :
    ∃ A : ℝ,0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (H : NormalForms k 3 5)
      (L : Vec k 6 →ₗ[k] Vec k 5) (c₀ u : Vec k 6), L.ker=k ∙ c₀ →
      (∀ x,L (sixTernarySquare x)=H.mapValue x) → ternaryPencilDet u c₀≠0 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (c : Vec k 5) (p w : Vec k 3),
      dot c (H.mapValue p)+eval p H.residual≠0 ∨ dot c (L u)+dot w p≠0 →
      ‖ternaryScalarFibreSum ψ H.mapValue H.residual c p (L u) w‖≤A*residueSize k := by
  obtain ⟨A,pos,transfer⟩ := fiveTernary_finiteLifts_scalarBound
  refine ⟨3*A,by positivity,?_⟩
  intro k _ _ _ H L c₀ u ker values proper ψ nt c p w off
  obtain ⟨E,card,read,cover⟩ := fiveTernary_regularPencil_lifts L c₀ u ker p proper
  exact (transfer k H L values ψ nt c p (L u) w E read cover off).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (mul_nonneg pos.le (Nat.cast_nonneg _))).trans_eq
      (by change (3:ℝ)*(A*residueSize k)=3*A*residueSize k; ring))

end DimensionGrowth
