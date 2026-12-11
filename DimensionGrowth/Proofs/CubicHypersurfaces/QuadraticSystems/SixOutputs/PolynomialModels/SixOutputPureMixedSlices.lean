/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputPureMixedOscillation
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingLevels
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineDifferential

/-! The original-field matched set at an exceptional nonzero centre
inherits the two-line description, both endpoint masks and translation
invariance. The scalar parameters are kept fixed throughout. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.PureMixedLine
variable {k : Type} [Field k]

def binary (x : Vec k 4) : Vec k 2 := ![x 0,x 1]

def exceptional (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (u : Vec k 2)
    (p x : Vec k 4) (b r : k) : Prop :=
  b*r*(b+r)≠0 ∧ M.mapValue (x+(r/(b+r)) • p)≠0 ∧ binary (T.symm (x+(r/(b+r)) • p))∈k ∙ u

private theorem pair_value {m f : ℕ} (M : NormalForms k m f) (x p : Vec k m) (b r : k) (nonopp : b+r≠0) :
    b • M.mapValue x+r • M.mapValue (x+p)=(b+r) • M.mapValue (x+(r/(b+r)) • p)+
      ((b+r)*(r/(b+r))*(1-r/(b+r))) • M.mapValue p := by
  have right : (b+r)*(r/(b+r))=r := by field_simp
  have left : (b+r)*(1-r/(b+r))=b := by rw [mul_sub,mul_one,right];ring
  funext i
  change b*eval x (M.outputs i)+r*eval (x+p) (M.outputs i)=(b+r)*eval (x+(r/(b+r)) • p) (M.outputs i)+_ * eval p (M.outputs i)
  rw [quadratic_endpoint_interpolation (M.quadratic i)]
  linear_combination -(eval x (M.outputs i))*left-(eval (x+p) (M.outputs i))*right

private theorem zero_iff (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1]) (x : Vec k 4) :
    A (baseLineQuadraticValue x)=0 ↔ binary x=0 := by
  constructor
  · intro hx
    have hit : baseLineQuadraticValue x∈A.ker := hx
    obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ hit)
    have h₀ : a*0=x 0^2 := congrFun eq 0
    have h₁ : a*0=x 1^2 := congrFun eq 2
    have x₀ : x 0=0 := sq_eq_zero_iff.mp (by simpa using h₀.symm)
    have x₁ : x 1=0 := sq_eq_zero_iff.mp (by simpa using h₁.symm)
    funext i;fin_cases i <;> assumption
  · intro hx
    rw [(baseLineQuadraticValue_zero x).mpr ⟨congrFun hx 0,congrFun hx 1⟩,map_zero]

theorem exceptional_slices [Fintype k] (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4)
    (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (p : Vec k 4) (v : Vec k 6) (b r : k) :
    let g := T (baseLineCoordinates k z)
    let S := matched {x | M.mapValue x≠0} M.mapValue p v (exceptional M T u p) b r
    (∀ x (t : k),x+t • g∈S ↔ x∈S) ∧ (Finset.univ.filter (·∈S)).card≤2*Fintype.card k := by
  intro g S
  let a := r/(b+r)
  let c (x : Vec k 4) := x+a • p
  have axis (x : Vec k 4) (s : k) : T.symm (x+s • g)=T.symm x+s • baseLineCoordinates k z := by
    rw [map_add,map_smul,T.symm_apply_apply]
  have bin (x : Vec k 4) (s : k) : binary (T.symm (x+s • g))=binary (T.symm x) := by
    rw [axis];funext i;fin_cases i <;> simp [binary,baseLineCoordinates]
  have val (x : Vec k 4) : M.mapValue x=A (baseLineQuadraticValue (T.symm x)) := by
    simpa only [T.apply_symm_apply] using vals (T.symm x)
  have mask (x : Vec k 4) (s : k) : M.mapValue (x+s • g)≠0 ↔ M.mapValue x≠0 := by
    rw [val (x+s • g),val x,ne_eq,ne_eq,zero_iff A u z ker,zero_iff A u z ker,bin]
  have shifted (x : Vec k 4) (s : k) : c (x+s • g)=c x+s • g := add_right_comm ..
  have translate (x : Vec k 4) (s : k) (ray : binary (T.symm x)∈k ∙ u) :
      M.mapValue (x+s • g)=M.mapValue x := by
    rw [val (x+s • g),val x,axis]
    simpa using SixOutputMovingLevels.parallelFibre_translate A u z ker (T.symm x) ray 1 s
  have closure (x : Vec k 4) (s : k) (hx : x∈S) : x+s • g∈S := by
    obtain ⟨⟨⟨h₀,h₁⟩,ns,active,ray⟩,freq⟩ := hx
    have ns' : b+r≠0 := right_ne_zero_of_mul ns
    have center : M.mapValue (c (x+s • g))=M.mapValue (c x) := (shifted x s) ▸ translate (c x) s ray
    refine ⟨⟨⟨(mask x s).mpr h₀,?_⟩,ns,?_,?_⟩,?_⟩
    · change M.mapValue (x+s • g+p)≠0
      rw [add_right_comm x (s • g) p];exact (mask (x+p) s).mpr h₁
    · exact center ▸ active
    · change binary (T.symm (c (x+s • g)))∈k ∙ u
      rw [shifted,bin];exact ray
    · rw [pair_value M (x+s • g) p b r ns',←freq,pair_value M x p b r ns']
      exact congrArg (fun w ↦ (b+r) • w+((b+r)*a*(1-a)) • M.mapValue p) center
  refine ⟨fun x s ↦ ⟨fun h ↦ ?_,closure x s⟩,?_⟩
  · simpa using closure (x+s • g) (-s) h
  by_cases existsPoint : S.Nonempty
  swap
  · have em := Set.not_nonempty_iff_eq_empty.mp existsPoint
    simp [em]
  obtain ⟨y,hy⟩ := existsPoint
  have ns : b+r≠0 := right_ne_zero_of_mul hy.1.2.1
  have active : M.mapValue (c y)≠0 := hy.1.2.2.1
  apply twoLine_card S g y (-(c y)-a • p)
  intro x hx
  have eq := hx.2.trans hy.2.symm
  rw [pair_value M x p b r ns,pair_value M y p b r ns] at eq
  have level : M.mapValue (c x)=M.mapValue (c y) := smul_right_injective _ ns (add_right_cancel eq)
  rw [val (c x),val (c y)] at level
  rw [val (c y)] at active
  obtain ⟨s,h | h⟩ := SixOutputMovingLevels.parallelFibre A u z ker (T.symm (c y)) (T.symm (c x)) active level
  · refine ⟨s,Or.inl ?_⟩
    have t := congrArg T h
    simp only [map_add,map_smul,T.apply_symm_apply] at t
    change x+a • p=(y+a • p)+s • g at t
    rw [add_right_comm y (a • p) (s • g)] at t
    exact add_right_cancel t
  · refine ⟨s,Or.inr ?_⟩
    have t := congrArg T h
    simp only [map_add,map_smul,map_neg,T.apply_symm_apply] at t
    change x+a • p= -(c y)+s • g at t
    rw [eq_sub_of_add_eq t];abel

/-- At a nonzero exceptional centre the quadratic coefficient of the
line phase is the polar at the axis applied to the original barycentre. -/
theorem exceptional_quadratic_bound_on [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (g : Vec k n) (axis : (e g).2=T (baseLineCoordinates k z))
    (P : Vec k 4 → Prop)
    (stable : ∀ y (a : k), P (y+a • T (baseLineCoordinates k z)) ↔ P y)
    (polar : ∀ v : Vec k n, M.mapValue (e v).2 ≠ 0 → binary (T.symm (e v).2) ∈ k ∙ u → P (e v).2 →
      v ⬝ᵥ gradientAt F g ≠ 0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3) (h l : Vec k n) :
    ‖scalarPiece ψ F {y | M.mapValue (e y).2≠0}
      (fun _ y b r ↦ exceptional M T u (e h).2 (e y).2 b r ∧ P ((e y).2+(r/(b+r)) • (e h).2)) h l‖≤
      4*residueSize k^6*Real.sqrt (residueSize k) := by
  let U := {x | M.mapValue x≠0}
  have slices := exceptional_slices M T A u z vals ker (e h).2 (normalCovector e l)
  let centre (x : Vec k 4) (b r : k) := x+(r/(b+r)) • (e h).2
  let keep (x : Vec k 4) (b r : k) := exceptional M T u (e h).2 x b r ∧ P (centre x b r)
  let S := matched U M.mapValue (e h).2 (normalCovector e l) (exceptional M T u (e h).2)
  let R := matched U M.mapValue (e h).2 (normalCovector e l) keep
  have mem (x b r) : x∈R b r ↔ x∈S b r ∧ P (centre x b r) := by
    change ((_ ∧ _ ∧ _) ∧ _) ↔ (_ ∧ _) ∧ _
    tauto
  apply oscillatory_bound F hom e M.mapValue (fun x ↦ eval x M.residual) U form h l g ψ nt odd p3 keep
  · intro b r x a
    rw [axis,mem,mem,(slices b r).1,show centre (x+a • T (baseLineCoordinates k z)) b r =
        centre x b r+a • T (baseLineCoordinates k z) from add_right_comm ..,stable]
  · intro b r
    apply le_trans (Finset.card_le_card _) (slices b r).2
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((mem x b r).mp (Finset.mem_filter.mp hx).2).1⟩
  · intro b r x hx
    obtain ⟨hit,retained⟩ := (mem x b r).mp hx
    have ns : b+r ≠ 0 := right_ne_zero_of_mul hit.1.2.1
    let w := e.symm (0,x)
    let v := w + (r/(b+r)) • h
    have coord : (e v).2 = x+(r/(b+r)) • (e h).2 := by
      simp only [v,w,map_add,map_smul,e.apply_symm_apply];rfl
    have nonzero := polar v (coord ▸ hit.1.2.2.1) (coord ▸ hit.1.2.2.2) (coord ▸ retained)
    have sum : b • w+r • (w+h)=(b+r) • v := by
      change b • w+r • (w+h)=(b+r) • (w+(r/(b+r)) • h)
      simp only [smul_add,smul_smul,show (b+r)*(r/(b+r))=r by field_simp,add_smul,add_assoc]
    apply Or.inr (Or.inl ?_)
    change (b • w+r • (w+h)) ⬝ᵥ gradientAt F g ≠ 0
    rw [sum,smul_dotProduct,smul_eq_mul]
    exact mul_ne_zero ns nonzero

/-- At a nonzero exceptional centre the quadratic coefficient of the
line phase is the polar at the axis applied to the original barycentre. -/
theorem exceptional_quadratic_bound [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (g : Vec k n) (axis : (e g).2=T (baseLineCoordinates k z))
    (polar : ∀ v : Vec k n, M.mapValue (e v).2 ≠ 0 → binary (T.symm (e v).2) ∈ k ∙ u →
      v ⬝ᵥ gradientAt F g ≠ 0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3) (h l : Vec k n) :
    ‖scalarPiece ψ F {y | M.mapValue (e y).2≠0}
      (fun _ y b r ↦ exceptional M T u (e h).2 (e y).2 b r) h l‖≤
      4*residueSize k^6*Real.sqrt (residueSize k) := by
  simpa only [and_true] using exceptional_quadratic_bound_on F hom e M T A u z vals ker form g axis
    (fun _ ↦ True) (fun _ _ ↦ Iff.rfl) (fun v hv ray _ ↦ polar v hv ray) ψ nt odd p3 h l

/-- In an original-field presentation with a nonzero cubic restriction
to the free direction, every shift and frequency satisfies the half-power
bound at the exceptional nonzero centres. -/
theorem exceptional_cubic_bound [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (e : Vec k n ≃ₗ[k] (Vec k 6 × Vec k 4))
    (M : NormalForms k 4 6) (T : Vec k 4 ≃ₗ[k] Vec k 4) (A : Vec k 7 →ₗ[k] Vec k 6) (u z : Vec k 2)
    (vals : ∀ x,M.mapValue (T x)=A (baseLineQuadraticValue x))
    (ker : A.ker=k ∙ ![0,0,0,u 0*z 0,u 0*z 1,u 1*z 0,u 1*z 1])
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (M.mapValue x)+eval x M.residual)
    (g : Vec k n) (axis : (e g).2=T (baseLineCoordinates k z)) (cubic : eval g F≠0)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (p3 : ringChar k≠3) (h l : Vec k n) :
    ‖scalarPiece ψ F {y | M.mapValue (e y).2≠0}
      (fun _ y b r ↦ exceptional M T u (e h).2 (e y).2 b r) h l‖≤
      4*residueSize k^6*Real.sqrt (residueSize k) := by
  let U := {x | M.mapValue x≠0}
  have slices := exceptional_slices M T A u z vals ker (e h).2 (normalCovector e l)
  apply oscillatory_bound F hom e M.mapValue (fun x ↦ eval x M.residual) U form h l g ψ nt odd p3
    (exceptional M T u (e h).2)
  · rw [axis];exact fun b r ↦ (slices b r).1
  · exact fun b r ↦ (slices b r).2
  · intro b r x hx
    exact Or.inl (mul_ne_zero (right_ne_zero_of_mul hx.1.2.1) cubic)

end DimensionGrowth.PureMixedLine
