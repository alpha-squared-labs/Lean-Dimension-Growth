/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Parametrise a normal quadratic level by z/y when its last coordinate
direction is isotropic and has nonzero polar. At most one slope loses
the linear equation for the third coordinate. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem normalLastAxis (v : Vec k 3) (head : v 0=0) (nonzero : v≠0) :
    ∃ W : Vec k 3 ≃ₗ[k] Vec k 3,(∀ t,W t 0=t 0) ∧ W ![0,0,1]=v := by
  classical
  let e (i : Fin 3) : Vec k 3 := Pi.single i 1
  let j : Fin 3 := if v 2=0 then 2 else 1
  let axis (i : Fin 3) := LinearMap.proj (R:=k) (φ:=fun _ : Fin 3 ↦ k) i
  let T := (axis 0).smulRight (e 0)+(axis 1).smulRight (e j)+(axis 2).smulRight v
  have eq (t : Vec k 3) : T t=t 0 • e 0+t 1 • e j+t 2 • v := rfl
  have first (t : Vec k 3) : T t 0=t 0 := by rw [eq];by_cases z : v 2=0 <;> simp [e,j,z,head]
  have inj : Function.Injective T := (injective_iff_map_eq_zero T).mpr (fun t h ↦ by
    have ht : t 0=0 := (first t).symm.trans (congrFun h 0)
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    rw [eq,ht,zero_smul,zero_add] at h1 h2
    by_cases z : v 2=0
    · have n1 : v 1≠0 := by intro hz;apply nonzero;funext i;fin_cases i <;> assumption
      have w : t 2=0 := by simpa [e,j,z,n1] using h1
      have b : t 1=0 := by simpa [e,j,z,w] using h2
      funext i;fin_cases i <;> assumption
    · have w : t 2=0 := by simpa [e,j,z] using h2
      have b : t 1=0 := by simpa [e,j,z,w] using h1
      funext i;fin_cases i <;> assumption)
  refine ⟨LinearEquiv.ofBijective T ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,first,?_⟩
  change T ![0,0,1]=v
  rw [eq];simp

theorem normalIsotropic_slope [Fintype k] [NeZero (2:k)] (P : Poly k 3) (hom : P.IsHomogeneous 2)
    (iso : eval ![0,0,1] P=0) (smooth : (quadricHessian k 3 P)*ᵥ![0,0,1]≠0) :
    ∃ (κ δ : k → k),(univ.filter fun s ↦ δ s=0).card≤1 ∧
      ∀ y s w : k,eval ![y,s*y,w] P=κ s*y^2+δ s*y*w := by
  let e : Vec k 3 := ![0,0,1]
  let V := (quadricHessian k 3 P)*ᵥe
  have vz : V 2=0 := by
    have d := (quadricHessian_spec hom).2.2 e
    change e ⬝ᵥ V=2*eval e P at d
    simpa [e,dotProduct,Fin.sum_univ_three,iso] using d
  have some : V 0≠0 ∨ V 1≠0 := by
    by_contra! van
    apply smooth
    change V=0
    funext i;fin_cases i
    · exact van.1
    · exact van.2
    · exact vz
  let κ (s : k) := eval ![1,s,0] P
  let δ (s : k) := V 0+s*V 1
  have count : (univ.filter fun s ↦ δ s=0).card≤1 := by
    by_cases ne : V 1=0
    · have nz := some.resolve_right (not_not.mpr ne)
      simp [δ,ne,nz]
    · apply card_le_one.mpr
      intro a ha b hb
      have u := (mem_filter.mp ha).2
      have v := (mem_filter.mp hb).2
      apply (mul_left_inj' ne).mp
      change V 0+a*V 1=0 at u
      change V 0+b*V 1=0 at v
      linear_combination u-v
  refine ⟨κ,δ,count,?_⟩
  intro y s w
  let z : Vec k 3 := ![1,s,0]
  have rep : y • z+w • e=![y,s*y,w] := by funext i;fin_cases i <;> simp [z,e,mul_comm]
  have delta := quadric_normalIncrement hom (y • z) (w • e)
  rw [rep,hom.eval_smul,hom.eval_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,show eval e P=0 from iso] at delta
  have val : V ⬝ᵥ z=δ s := by simp [dotProduct,Fin.sum_univ_three,z,δ,mul_comm]
  change eval ![y,s*y,w] P=y^2*κ s + w*(y*(V ⬝ᵥ z)) + w^2*0 at delta
  rw [val] at delta
  change _=κ s*y^2+δ s*y*w
  linear_combination delta

end DimensionGrowth
