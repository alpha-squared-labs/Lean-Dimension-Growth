/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineFrequencyGraph
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Two evaluations of the residual polynomial, together with the
three tangent frequency coordinates, give five independent linear
coordinates at every nonzero multiple of the extra base point. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private def baseLineRayEvaluate (G : Poly k 4) (T p : Vec k 4) (d : k) : Poly k 1 :=
  aeval (fun i ↦ C (T i)+C (d*p i)*X 0) G

private theorem baseLineRayEvaluate_degree (G : Poly k 4) (hom : G.IsHomogeneous 3) (T p : Vec k 4) (d : k) :
    (baseLineRayEvaluate G T p d).totalDegree≤3 := by
  apply (totalDegree_aeval_le (D:=1) G _).trans ((mul_one _).le.trans hom.totalDegree_le)
  intro i _
  exact (totalDegree_add ..).trans (max_le (by simp only [totalDegree_C]; decide)
    ((totalDegree_mul ..).trans (by rw [totalDegree_C,totalDegree_X])))

private theorem baseLineRayEvaluate_eval (G : Poly k 4) (T p : Vec k 4) (d : k) (a : Vec k 1) :
    eval a (baseLineRayEvaluate G T p d)=eval (T+(d*a 0) • p) G := by
  change aeval (R:=k) a (aeval _ G)=_
  rw [comp_aeval_apply,aeval_eq_eval]
  apply congrArg (fun y : Vec k 4 ↦ eval y G)
  funext i
  simp [Pi.smul_apply,smul_eq_mul]
  ring

private theorem baseLineMixedMap_scaled (a : k) (p : Vec k 4) (z : Vec k 2) :
    baseLineMixedMap (a • p) z=a • baseLineMixedMap p z := by
  funext i;fin_cases i <;> simp [baseLineMixedMap] <;> ring

/-- Fixing one allowed ratio and evaluating on the two coordinate axes
works simultaneously for every nonzero ray parameter. The five prescribed
linear coordinates vary with right hand sides of degree at most three. -/
theorem baseLineRay_frequencyTests (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (G : Poly k 4) (hom : G.IsHomogeneous 3) (p : Vec k 4) (off : p 0≠0 ∨ p 1≠0)
    (base : A (baseLineQuadraticValue p)=0) (ρ : k) (nρ : ρ≠0) (n₁ : ρ≠1) :
    ∃ (L : Vec k 10 →ₗ[k] Vec k 5) (P : Fin 5 → Poly k 1),Function.Surjective L ∧
      (∀ i,(P i).totalDegree≤3) ∧ ∀ (a : k) (c : Vec k 6) (l : Vec k 4), a≠0 →
        baseLineEndpointPhase G (a • p) (A.comp (baseLineMixedMap (a • p))) c=0 →
        l 2=0 → l 3=0 → dot l (a • p)=0 →
        a • L (Fin.append c l)=fun i ↦ eval ![a] (P i) := by
  let Γ := A.comp (baseLineMixedMap p)
  have inj : Function.Injective Γ := baseLineQuotient_transverse_injective A one p off base
  let D := dotProductEquiv k (Fin 6)
  let B := dotProductEquiv k (Fin 2)
  let R := B.symm.toLinearMap.comp (Γ.dualMap.comp D.toLinearMap)
  have sur : Function.Surjective R := B.symm.surjective.comp ((LinearMap.dualMap_surjective_of_injective inj).comp D.surjective)
  let axis (i : Fin 2) : Vec k 2 := Pi.single i 1
  have cov (c : Vec k 6) (i : Fin 2) : R c i=dot c (Γ (axis i)) :=
    (dotProduct_single_one (R c) i).symm.trans (DFunLike.congr_fun (B.apply_symm_apply (Γ.dualMap (D c))) (axis i))
  obtain ⟨B',sur',freq⟩ := baseLineEndpointPhase_frequencyRank p off
  let m := ρ*(1-ρ)
  have nm : m≠0 := mul_ne_zero nρ (sub_ne_zero.mpr n₁.symm)
  let C' := m • R
  have surC : Function.Surjective C' := by
    intro b
    obtain ⟨x,hx⟩ := sur (m⁻¹ • b)
    exact ⟨x,by change m • R x=b;rw [hx,smul_inv_smul₀ nm]⟩
  let E := splitEndpointCoordinates k 6 4
  let F := splitEndpointCoordinates k 2 3
  let L := F.symm.toLinearMap.comp ((C'.prodMap B').comp E.toLinearMap)
  have onto : Function.Surjective L := by
    intro b
    obtain ⟨c,hc⟩ := surC (F b).1
    obtain ⟨l,hl⟩ := sur' (F b).2
    refine ⟨E.symm (c,l),?_⟩
    change F.symm (C' (E (E.symm (c,l))).1,B' (E (E.symm (c,l))).2)=b
    rw [E.apply_symm_apply];simp only [hc,hl,Prod.mk.eta,F.symm_apply_apply]
  let T (i : Fin 2) := baseLineCoordinates k (axis i)
  let q (i : Fin 2) := -((1-ρ) • baseLineRayEvaluate G (T i) p (-ρ)+ρ • baseLineRayEvaluate G (T i) p (1-ρ))
  let P := Fin.append q (0 : Fin 3 → Poly k 1)
  refine ⟨L,P,onto,?_,?_⟩
  · intro i
    cases i using Fin.addCases (m:=2) (n:=3) with
    | left i =>
      rw [show P (i.castAdd 3)=q i from Fin.append_left ..]
      dsimp only [q]
      rw [totalDegree_neg]
      exact (totalDegree_add ..).trans
        (max_le ((totalDegree_smul_le ..).trans (baseLineRayEvaluate_degree G hom _ _ _))
          ((totalDegree_smul_le ..).trans (baseLineRayEvaluate_degree G hom _ _ _)))
    | right i =>
      rw [show P (i.natAdd 2)=0 from Fin.append_right ..];simp
  intro a c l na zero l₂ l₃ lp
  have lp' : dot l p=0 := (mul_eq_zero.mp ((dotProduct_smul a l p).symm.trans lp)).resolve_left na
  have bl : B' l=0 := by rw [freq];funext i;fin_cases i <;> assumption
  have evalL : L (Fin.append c l)=Fin.append (C' c) (B' l) := by
    change L (E.symm (c,l))=_
    change F.symm (C' (E (E.symm (c,l))).1,B' (E (E.symm (c,l))).2)=_
    rw [E.apply_symm_apply];rfl
  rw [evalL,bl]
  funext j
  cases j using Fin.addCases (m:=2) (n:=3) with
  | left i =>
    let z := axis i
    let x : Vec k 3 := ![z 0,z 1,ρ]
    have coords : baseLinePhasePlane k x=z := by funext j;fin_cases j <;> rfl
    have ev := (baseLineEndpointPhase_eval G (a • p) (A.comp (baseLineMixedMap (a • p))) c x).symm.trans
      ((congrArg (eval x) zero).trans (map_zero _))
    rw [coords,show x 2=ρ from rfl] at ev
    change (1-ρ)*eval (T i-ρ • (a • p)) G+ρ*eval (T i+(1-ρ) • (a • p)) G+
      m*dot c (A (baseLineMixedMap (a • p) z))=0 at ev
    rw [baseLineMixedMap_scaled,map_smul,show dot c (a • A (baseLineMixedMap p z))=a*dot c (Γ z) from dotProduct_smul ..,
      ←cov c i] at ev
    change a*(Fin.append (C' c) (0:Vec k 3) (i.castAdd 3))=eval ![a] (P (i.castAdd 3))
    rw [Fin.append_left,show P (i.castAdd 3)=q i from Fin.append_left ..]
    simp only [q,smul_eq_C_mul,map_neg,map_add,map_mul,eval_C,baseLineRayEvaluate_eval,Matrix.cons_val_zero]
    change a*(m*R c i)=_
    have left : T i-ρ • (a • p)=T i+((-ρ)*a) • p := by rw [sub_eq_add_neg,←neg_smul,smul_smul]
    have right : T i+(1-ρ) • (a • p)=T i+((1-ρ)*a) • p := by rw [smul_smul]
    rw [left,right] at ev
    linear_combination ev
  | right i =>
    change a*(Fin.append (C' c) (0:Vec k 3) (i.natAdd 2))=eval ![a] (P (i.natAdd 2))
    rw [Fin.append_right,show P (i.natAdd 2)=0 from Fin.append_right ..,map_zero];exact mul_zero _

end DimensionGrowth
