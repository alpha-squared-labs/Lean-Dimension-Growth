/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentrePhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingShear
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! The tangential quadratic, all ternary outputs, and the normal
cubic are extracted from a marked flag over its field of definition. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem normalFlag_quadricBlockFrame_radical {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {N R : ℕ} {F : Poly k (N+3)} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k (N+3))} (flag : normalFlag F A S H R) (width : finrank k S=N) :
    ∃ (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (B : Fin N → Poly k 3) (C : Poly k 3),
      M.IsSymm ∧ M.rank=R ∧ (∀ i,(B i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
      (∀ v,v∈S ↔ (E v).2=0) ∧ (∀ v,v∈H ↔ (E v).2 0=0) ∧
      (∀ x t, eval (E.symm (x,t)) F = quadricZeroCentreModel M B (fun u ↦ eval u C) x t) ∧
      (∀ x t, eval (E.symm (0,t)) (polar F (E.symm (x,0))) = x ⬝ᵥ quadricZeroCentreOutputs B t) ∧
      ∀ c, M *ᵥ c=0 → ∀ v∈S, hessian F (E.symm (c,0)) *ᵥ v=0 := by
  classical
  obtain ⟨j,y,J,Q,tests,_,rank,hyper,range⟩ := flagFrame_of_normalFlag_withSpan hom flag width
  let l := dotProductEquiv k (Fin (N+3)) y
  let p : Vec k (N+3) := Pi.single j 1
  have lp : l p=1 := by change y ⬝ᵥ Pi.single j 1=1; simpa using tests.1
  obtain ⟨D,_,_,cover⟩ := Pencil.complementFrame (s:=2) S H flag.2.1 (by have := flag.2.2.1;omega)
  have dh (z : Vec k 2) : D z ∈ H := (show D.range≤H from cover ▸ (le_sup_left : D.range≤D.range⊔S)) (LinearMap.mem_range_self D z)
  let T : Vec k 3 →ₗ[k] Vec k (N+3) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) 0).smulRight p +
    D.comp (LinearMap.pi fun i : Fin 2 ↦ LinearMap.proj i.succ)
  have tv (t : Vec k 3) : T t = t 0 • p + D (Fin.tail t) := rfl
  have vanH {v : Vec k (N+3)} (h : v∈H) : l v=0 := (show v∈l.ker from hyper.symm ▸ h)
  have normal (t) : l (T t)=t 0 := by
    rw [tv,map_add,map_smul,lp,show l (D (Fin.tail t))=0 from vanH (dh (Fin.tail t)),add_zero,smul_eq_mul,mul_one]
  let W := J.mulVecLin.coprod T
  have wv (x t) : W (x,t)=J *ᵥ x+T t := rfl
  have js (x) : J *ᵥ x ∈ S := range ▸ LinearMap.mem_range_self J.mulVecLin x
  have jw (x) : l (J *ᵥ x)=0 := vanH (flag.2.1 (js x))
  have onto : Function.Surjective W := by
    intro v
    have vh : v-l v • p∈H := by rw [←hyper];change l (v-l v • p)=0;simp [lp]
    obtain ⟨_,⟨z,rfl⟩,s,hs,eq⟩ := Submodule.mem_sup.mp (cover ▸ vh)
    obtain ⟨x,rfl⟩ : s∈J.mulVecLin.range := range ▸ hs
    refine ⟨(x,Fin.cons (l v) z),?_⟩
    rw [wv,tv,Fin.cons_zero,Fin.tail_cons]
    change D z+J *ᵥ x=v-l v • p at eq
    linear_combination (norm := abel) eq
  have dims : finrank k (Vec k N × Vec k 3)=finrank k (Vec k (N+3)) := by simp
  let E := (LinearEquiv.ofBijective W ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩).symm
  have ew (x t) : E.symm (x,t)=J *ᵥ x + T t := rfl
  let M := Jᵀ * Q * J
  let B (i : Fin N) := linearPullback T (polar F (J *ᵥ Pi.single i 1))
  let C := linearPullback T F
  have sym : M.IsSymm := by
    change (Jᵀ * Q * J)ᵀ=Jᵀ * Q * J
    rw [transpose_mul,transpose_mul,tests.2.1.eq,transpose_transpose,Matrix.mul_assoc]
  have gram (x) : quad Q (J *ᵥ x)=quad M x := by
    change _ = x ⬝ᵥ (Jᵀ*Q*J) *ᵥ x
    rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec]
    exact dotProduct_comm ..
  have gradients (x) : gradientAt F (J *ᵥ x) = quad M x • y := by
    ext i
    exact ((flagFrame_gradientGrid F hom J y Q).mp tests.2.2.2 _ (range ▸ js x) i).trans (by rw [gram];rfl)
  have mixed (x t) : eval (J *ᵥ x) (polar F (T t))=t 0 * quad M x := by
    rw [eval_polar_eq_dot_gradient]
    change T t ⬝ᵥ gradientAt F (J *ᵥ x)=_
    rw [gradients,dotProduct_smul,dotProduct_comm (T t) y]
    change quad M x * l (T t)=_
    rw [normal,mul_comm]
  have zero (x) : eval (J *ᵥ x) F = 0 := by
    apply (mul_eq_zero.mp (show 3 * eval (J *ᵥ x) F=0 from ?_)).resolve_left (NeZero.ne (3:k))
    rw [←cubic_selfPolar hom]
    exact normalFlag_sectionTangents flag (js x) (flag.2.1 (js x))
  have binary (x t) : eval (T t) (polar F (J *ᵥ x))= x ⬝ᵥ quadricZeroCentreOutputs B t := by
    rw [eval_polar_eq_dot_gradient]
    change (J *ᵥ x) ⬝ᵥ gradientAt F (T t)=_
    rw [dotProduct_comm (J *ᵥ x),←dotProduct_transpose_mulVec J]
    apply congrArg (x ⬝ᵥ ·)
    funext i
    change (Jᵀ *ᵥ gradientAt F (T t)) i = eval t (linearPullback T _)
    rw [eval_linearPullback,eval_polar_eq_dot_gradient]
    change _=(J *ᵥ Pi.single i 1) ⬝ᵥ gradientAt F (T t)
    rw [dotProduct_comm (J *ᵥ _),←dotProduct_transpose_mulVec J,single_dotProduct,one_mul]
  refine ⟨E,M,B,C,sym,rank,fun i ↦ homogeneous_linearPullback T (cubicPolar_homogeneous hom _),
    homogeneous_linearPullback T hom,?_,?_,?_,?_,?_⟩
  · intro v
    constructor
    · intro hv
      obtain ⟨x,ex⟩ : v∈J.mulVecLin.range := range ▸ hv
      have eq : E.symm (x,0)=v := by rw [ew,map_zero,add_zero];exact ex
      exact congrArg Prod.snd ((congrArg E eq).symm.trans (E.apply_symm_apply _))
    · intro h
      have eq : E.symm ((E v).1,0)=v := by rw [←h,E.symm_apply_apply]
      rw [←eq,ew,map_zero,add_zero]
      exact js _
  · intro v
    obtain ⟨⟨x,t⟩,rfl⟩ := E.symm.surjective v
    rw [E.apply_symm_apply,ew,←hyper]
    change l (J *ᵥ x+T t)=0 ↔ t 0=0
    rw [map_add,jw,zero_add,normal]
  · intro x t
    rw [ew,cubic_add_polars hom,zero,zero_add,mixed,binary,dotProduct_comm x]
    change eval (T t) F + _ + _ = _+_+eval t (linearPullback T F)
    rw [eval_linearPullback]
    unfold dot dotProduct
    ring
  · intro x t
    rw [ew,ew,map_zero,add_zero,mulVec_zero,zero_add]
    exact binary x t
  · intro c ker v hv
    obtain ⟨a,rfl⟩ : v∈J.mulVecLin.range := range ▸ hv
    have grad (u) (hu : u∈S) := (flagFrame_gradientGrid F hom J y Q).mp tests.2.2.2 u (range ▸ hu)
    rw [ew,map_zero,add_zero,cubicHessian_mul_swap hom]
    change hessian F (J *ᵥ a) *ᵥ (J *ᵥ c)=0
    rw [normalGradient_hessianPair hom tests.2.1 grad (js a) (js c)]
    have pair : (J *ᵥ a) ⬝ᵥ Q *ᵥ (J *ᵥ c)=a ⬝ᵥ M *ᵥ c := by
      change _ = a ⬝ᵥ (Jᵀ*Q*J) *ᵥ c
      rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_transpose_mulVec]
      exact dotProduct_comm ..
    rw [pair,ker,dotProduct_zero,mul_zero,zero_smul]

theorem normalFlag_quadricBlockFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {N R : ℕ} {F : Poly k (N+3)} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k (N+3))} (flag : normalFlag F A S H R) (width : finrank k S=N) :
    ∃ (E : Vec k (N+3) ≃ₗ[k] (Vec k N × Vec k 3)) (M : Mat k N) (B : Fin N → Poly k 3) (C : Poly k 3),
      M.IsSymm ∧ M.rank=R ∧ (∀ i,(B i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
      (∀ v,v∈S ↔ (E v).2=0) ∧ (∀ v,v∈H ↔ (E v).2 0=0) ∧
      (∀ x t, eval (E.symm (x,t)) F = quadricZeroCentreModel M B (fun u ↦ eval u C) x t) ∧
      ∀ x t, eval (E.symm (0,t)) (polar F (E.symm (x,0))) = x ⬝ᵥ quadricZeroCentreOutputs B t := by
  obtain ⟨E,M,B,C,sm,r,bh,ch,span,hyper,form,bin,_⟩ := normalFlag_quadricBlockFrame_radical hom flag width
  exact ⟨E,M,B,C,sm,r,bh,ch,span,hyper,form,bin⟩

end DimensionGrowth
