/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightModels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.FourMovingShear
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.InvariantTraceResidual
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputSingularSpan
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres

/-! Tangential integration with any number of normal coordinates.
The normal defining H remains the distinguished first coordinate. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem normalFlag_groundNormalFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {N m n R : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k n)} (flag : normalFlag F A S H R)
    (width : finrank k S=N) (ambient : N+(m+1)=n) :
    ∃ (E : Vec k n ≃ₗ[k] (Vec k N × Vec k (m+1))) (M : Mat k N)
      (B : Fin N → Poly k (m+1)) (C : Poly k (m+1)),
      M.IsSymm ∧ M.rank=R ∧ (∀ i,(B i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
      (∀ v,v∈S ↔ (E v).2=0) ∧ (∀ v,v∈H ↔ (E v).2 0=0) ∧
      (∀ x t, eval (E.symm (x,t)) F = t 0 * quad M x + dot (fun i ↦ eval t (B i)) x + eval t C) ∧
      ∀ x t, eval (E.symm (0,t)) (polar F (E.symm (x,0))) = x ⬝ᵥ fun i ↦ eval t (B i) := by
  classical
  obtain ⟨j,y,J,Q,tests,_,rank,hyper,range⟩ := flagFrame_of_normalFlag_withSpan hom flag width
  let l := dotProductEquiv k (Fin (n)) y
  let p : Vec k (n) := Pi.single j 1
  have lp : l p=1 := by change y ⬝ᵥ Pi.single j 1=1; simpa using tests.1
  obtain ⟨D,_,_,cover⟩ := Pencil.complementFrame (s:=m) S H flag.2.1 (by have := flag.2.2.1;omega)
  have dh (z : Vec k m) : D z ∈ H := (show D.range≤H from cover ▸ (le_sup_left : D.range≤D.range⊔S)) (LinearMap.mem_range_self D z)
  let T : Vec k (m+1) →ₗ[k] Vec k (n) := (LinearMap.proj (R:=k) (φ:=fun _ : Fin (m+1) ↦ k) 0).smulRight p +
    D.comp (LinearMap.pi fun i : Fin m ↦ LinearMap.proj i.succ)
  have tv (t : Vec k (m+1)) : T t = t 0 • p + D (Fin.tail t) := rfl
  have vanH {v : Vec k (n)} (h : v∈H) : l v=0 := (show v∈l.ker from hyper.symm ▸ h)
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
  have dims : finrank k (Vec k N × Vec k (m+1))=finrank k (Vec k (n)) := by simpa using ambient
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
  have binary (x t) : eval (T t) (polar F (J *ᵥ x))= x ⬝ᵥ (fun i ↦ eval t (B i)) := by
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
    homogeneous_linearPullback T hom,?_,?_,?_,?_⟩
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

end DimensionGrowth
