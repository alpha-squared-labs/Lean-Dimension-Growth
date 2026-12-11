/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricFrames
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRationalFrame

/-! Rational polynomial coordinates for the six-output open of the endpoint incidence estimates
for quadratic outputs, with the original cubic and its possible residual term. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem sixTernary_openPolynomialFrame {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)]
    (F : Poly k 9) (hom : F.IsHomogeneous 3) (geom : geomNormal F 3 6 (fun _ ↦ True)) :
    ∃ (e : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (H : NormalForms k 3 6) (M : NormalForms (Alg k) 3 6),
      (∀ i,M.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  obtain ⟨N₀,P,_⟩ := geom
  obtain ⟨e,_,M,h,g,_,_,_,values,form⟩ := NormalForms.baseFree_rationalFrame
    (F:=F) (t:=3) (f:=6) ⟨N₀,P,sixTernary_base_empty N₀⟩
  let φ := algebraMap k (Alg k)
  choose q quad eq using fun i ↦ rationalHomogeneousQuadratic_of_values
    (fun x ↦ h x i) (M.outputs i) (M.quadratic i) (fun x ↦ congrFun (values x) i)
  have ind := M.independent
  have lin : LinearIndependent k q := by
    rw [Fintype.linearIndependent_iff] at ind ⊢
    intro c zero i
    apply φ.injective
    rw [map_zero]
    apply ind (fun j ↦ φ (c j)) _ i
    simpa only [←eq,smul_eq_C_mul,map_sum,map_mul,map_C,geometric,map_zero,φ] using congrArg (map φ) zero
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3))
  let G := linearPullback R F
  let H : NormalForms k 3 6 := ⟨q,quad,lin,G,homogeneous_linearPullback R hom⟩
  refine ⟨e,H,M,fun i ↦ (eq i).symm,?_⟩
  intro a x
  have v : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
    ((congrArg (eval _) (eq i)).trans (congrFun (values x) i).symm))
  have rg : eval x H.residual=g x := by
    rw [show H.residual=linearPullback R F from rfl,eval_linearPullback]
    change eval (e.symm (0,x)) F=g x
    simpa only [show dot (0:Vec k 6) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x
  rw [v,rg]
  exact form a x

end DimensionGrowth
