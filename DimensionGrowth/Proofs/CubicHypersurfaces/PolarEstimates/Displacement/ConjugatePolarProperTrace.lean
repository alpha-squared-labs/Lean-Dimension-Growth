/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ConjugateLowPolarBoundary
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.RepeatedBoundaryDimension
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A linear equation nonzero on both tangent quadric spans cannot
divide the boundary cubic. Division on either marked span gives the
same quadratic, invariant under their sum. A factor of this kind
would therefore force a double linear factor on the boundary. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

private theorem tangentFlag_factorQuotient {F : Poly k n} (cubic : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} {r : ℕ} (flag : normalFlag F A S H r)
    (a : Vec k n) (hit : ∃ s∈S, a ⬝ᵥ s ≠ 0) (van : ∀ x ∈ H, a ⬝ᵥ x=0 → eval x F=0) :
    ∃ Q : Poly k n, Q.IsHomogeneous 2 ∧ (∀ x ∈ H, eval x F=(a ⬝ᵥ x)*eval x Q) ∧
      ∀ x ∈ H, ∀ u ∈ S, eval (x+u) Q=eval x Q := by
  obtain ⟨z,hz,az⟩ := hit
  let s := (a ⬝ᵥ z)⁻¹ • z
  have hs : s∈S := S.smul_mem _ hz
  have unit : a ⬝ᵥ s=1 := by simp [s,dotProduct_smul,az]
  have root := sharedFlag_spansSumZero cubic flag flag s ((show S≤S ⊔ S from le_sup_left) hs)
  obtain ⟨_,sh,_,y,M,_,sym,hyper,grad,_,_⟩ := flag
  have ann {x : Vec k n} (hx : x∈H) : y ⬝ᵥ x=0 := (Set.ext_iff.mp hyper x).mp hx
  have pol {x v : Vec k n} (hx : x∈S) (hv : v∈H) : eval x (polar F v)=0 := by
    rw [eval_polar_eq_dot_gradient]
    change v ⬝ᵥ gradientAt F x=0
    rw [show gradientAt F x=quad M x • y from funext (grad _ hx),dotProduct_smul,smul_eq_mul,dotProduct_comm v y,ann hv,mul_zero]
  let Q := polar F s
  have hQ := cubicPolar_homogeneous cubic s
  refine ⟨Q,hQ,?_,?_⟩
  · intro x hx
    have eq := residual_normalEquation cubic H a s (sh hs) (unit ▸ one_ne_zero) root van x hx
    rwa [traceResidualQuadric_value,unit,pol hs hx,mul_zero,sub_zero,one_mul,one_pow,one_mul] at eq
  · intro x hx u hu
    have col := normalGradient_hessianPair cubic sym grad hs hu
    have orth : (hessian F s *ᵥ u) ⬝ᵥ x=0 := by rw [col,smul_dotProduct,smul_eq_mul,ann hx,mul_zero]
    rw [quadric_normalIncrement hQ]
    change eval x Q+(cubicHessianMap F s *ᵥ u) ⬝ᵥ x+eval u (polar F s)=_
    rw [cubicHessianMap_apply cubic,orth,pol hu (sh hs),add_zero,add_zero]

/-- If the two marked spans generate a hyperplane in the normal
hyperplane, any linear trace meeting both spans properly has a
nonzero point of the cubic boundary. -/
theorem conjugatePolar_properSecondTrace {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3) {A A' S S' H : Submodule (Alg K) (Vec (Alg K) n)}
    {r r' : ℕ} (flag : normalFlag (geometric F) A S H r) (flag' : normalFlag (geometric F) A' S' H r')
    (codOne : finrank (Alg K) (S ⊔ S' : Submodule (Alg K) (Vec (Alg K) n))+1=finrank (Alg K) H)
    (a : Vec (Alg K) n) (hits : ∃ s∈S, a ⬝ᵥ s≠0) (hits' : ∃ s∈S', a ⬝ᵥ s≠0) :
    ∃ x∈H, a ⬝ᵥ x=0 ∧ eval x (geometric F)≠0 := by
  by_contra! vanish
  let T := S ⊔ S'
  have inc : T≤H := sup_le flag.2.1 flag'.2.1
  obtain ⟨Q,hQ,rep,tr⟩ := tangentFlag_factorQuotient (hom.map _) flag a hits vanish
  obtain ⟨Q',_,rep',tr'⟩ := tangentFlag_factorQuotient (hom.map _) flag' a hits' vanish
  obtain ⟨s,hs,active⟩ := hits
  let I := vanishingIdeal (Alg K) (H : Set (Vec (Alg K) n))
  have hd : 0 < finrank (Alg K) H := by change finrank (Alg K) T+1=finrank (Alg K) H at codOne; omega
  have prime : I.IsPrime := (subspaceIdeal_dimension H (d:=finrank (Alg K) H-1) (by omega)).1.2.1
  have lin (v x : Vec (Alg K) n) : eval x (linForm v)=v ⬝ᵥ x := by simp [linForm,dotProduct]
  have zero : linForm a*(Q-Q')∈I := by
    intro x hx
    change eval x (linForm a*(Q-Q'))=0
    rw [map_mul,map_sub,lin,mul_sub,← rep x hx,← rep' x hx,sub_self]
  have difference := (prime.mem_or_mem zero).resolve_left (fun h ↦ active ((lin a s).symm.trans (h _ (flag.2.1 hs))))
  have same {x : Vec (Alg K) n} (hx : x∈H) : eval x Q=eval x Q' :=
    sub_eq_zero.mp (show eval x Q-eval x Q'=0 from (map_sub (eval x) Q Q').symm.trans (difference _ hx))
  have both (x : Vec (Alg K) n) (hx : x∈H) (u : Vec (Alg K) n) (hu : u∈T) : eval (x+u) Q=eval x Q := by
    obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
    rw [← add_assoc,same (H.add_mem (H.add_mem hx (flag.2.1 hv)) (flag'.2.1 hw)),tr' (x+v) (H.add_mem hx (flag.2.1 hv)) w hw,
      ← same (H.add_mem hx (flag.2.1 hv)),tr x hx v hv]
  obtain ⟨t,ht,nt⟩ := Set.not_subset.mp (show ¬(H : Set (Vec (Alg K) n)) ⊆ T from fun le ↦ by
    have bound := Submodule.finrank_mono (show H≤T from le); change finrank (Alg K) T+1=finrank (Alg K) H at codOne; omega)
  obtain ⟨f,nf,ker⟩ := T.exists_le_ker_of_notMem nt
  let w := (f t)⁻¹ • f
  have wt : w t=1 := by simp [w,nf]
  have kills {u : Vec (Alg K) n} (hu : u∈T) : w u=0 := by simp [w,show f u=0 from ker hu]
  have span : T ⊔ (Alg K) ∙ t=H := Submodule.eq_of_le_of_finrank_eq
    (sup_le inc ((Submodule.span_singleton_le_iff_mem ..).mpr ht)) ((Submodule.finrank_sup_span_singleton nt).trans codOne)
  have only (x : Vec (Alg K) n) (hx : x∈H) : eval x Q=(w x)^2*eval t Q := by
    obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp (show x∈T ⊔ (Alg K) ∙ t from span ▸ hx)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [← eq,add_comm u _,both _ (H.smul_mem _ ht) u hu,map_add,kills hu,map_smul,wt,add_zero]
    simpa using hQ.eval_smul c t
  obtain ⟨_,_,_,y,_,ny,_,hyper,_,_,_⟩ := flag
  have homogeneous (v : Vec (Alg K) n) : (linForm v).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X (Alg K) i).C_mul _
  have nonzero : linForm y ≠ 0 := by
    intro eq; apply ny; funext i
    simpa [linForm,Pi.single_apply] using congrArg (eval (Pi.single i (1:Alg K))) eq
  apply codimThree_noSquaredLinearFactor hom cod (linForm y) (functionalPolynomial w)
    (C (eval t Q)*linForm a) (homogeneous _) nonzero (functionalPolynomial_hom _) ((homogeneous a).C_mul _)
  intro x zero
  have inH : x∈H := (Set.ext_iff.mp hyper x).mpr ((lin y x).symm.trans zero)
  rw [show eval x (geometric F)=_ from rep x inH,only x inH,eval_functionalPolynomial,map_mul,eval_C,lin]
  ring

end DimensionGrowth
