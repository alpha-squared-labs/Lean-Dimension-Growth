/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Descent of the polynomial five-output presentation over any finite
residue field of odd characteristic. Six rational axis and pair values
recover every geometric ternary homogeneous quadratic coefficient. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private def readTernaryQuadratic (g : Vec k 3 → k) : Poly k 3 :=
  let a := g ![1,0,0]
  let b := g ![0,1,0]
  let c := g ![0,0,1]
  C a*X 0^2+C (g ![1,1,0]-a-b)*(X 0*X 1)+C (g ![1,0,1]-a-c)*(X 0*X 2)+
    C b*X 1^2+C (g ![0,1,1]-b-c)*(X 1*X 2)+C c*X 2^2

private theorem readTernaryQuadratic_hom (g : Vec k 3 → k) : (readTernaryQuadratic g).IsHomogeneous 2 := by
  have sq (i : Fin 3) (a : k) : (C a*X i^2).IsHomogeneous 2 := (isHomogeneous_X_pow _ _).C_mul _
  have pr (i j : Fin 3) (a : k) : (C a*(X i*X j)).IsHomogeneous 2 := ((isHomogeneous_X k i).mul (isHomogeneous_X k j)).C_mul _
  exact (((((sq ..).add (pr ..)).add (pr ..)).add (sq ..)).add (pr ..)).add (sq ..)

private theorem readTernaryQuadratic_eq [Infinite k] (Q : Poly k 3) (hom : Q.IsHomogeneous 2) :
    readTernaryQuadratic (fun x ↦ eval x Q)=Q := by
  let N := squareNormalForms k
  obtain ⟨c,hc⟩ := (sixQuadricsEquiv N).surjective ⟨Q,hom⟩
  have value (x) : eval x Q=dot c (sixTernarySquare x) := by
    have eq := combination_eval N c x
    rw [hc] at eq
    exact eq.trans (congrArg (dot c) (funext (square_eval x)))
  apply MvPolynomial.funext
  intro x
  simp only [readTernaryQuadratic,map_add,map_mul,eval_C,map_pow,eval_X,value]
  simp [dot,sixTernarySquare,Fin.sum_univ_succ]
  ring

private theorem readTernaryQuadratic_geometric (g : Vec k 3 → k) (Q : Poly (Alg k) 3) (hom : Q.IsHomogeneous 2)
    (over : ∀ x,algebraMap k (Alg k) (g x)=eval (extendVec (algebraMap k (Alg k)) x) Q) :
    geometric (readTernaryQuadratic g)=Q := by
  let ι := algebraMap k (Alg k)
  have vec (a b c : k) : extendVec ι ![a,b,c]=![ι a,ι b,ι c] := by funext i;fin_cases i <;> rfl
  have over' (x) : ι (g x)=eval (extendVec ι x) Q := over x
  conv_rhs => rw [←readTernaryQuadratic_eq Q hom]
  simp only [geometric,readTernaryQuadratic,map_add,map_mul,map_pow,map_C,map_X,map_sub,
    show algebraMap k (Alg k)=ι from rfl,over',vec,map_zero,map_one]

/-- A geometric five-quadric presentation in eight ambient variables
has a rational polynomial presentation in the original field, with an
invertible adapted frame. The projective base may be nonempty. -/
theorem fiveTernary_rationalPolynomialFrame [IsGalois k (Alg k)] [NeZero (2:k)] (F : Poly k 8)
    (hom : F.IsHomogeneous 3) (geom : geomNormal F 3 5 (fun _ ↦ True)) :
    ∃ (e : Vec k 8 ≃ₗ[k] (Vec k 5 × Vec k 3)) (H : NormalForms k 3 5) (N : NormalForms (Alg k) 3 5),
      (∀ i,N.outputs i=geometric (H.outputs i)) ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  let K := Alg k
  let φ := algebraMap k K
  obtain ⟨M,⟨L,onto,val⟩,_⟩ := geom
  have dims : finrank K (Vec K 8)=finrank K (Vec K 5 × Vec K 3) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (5+3) 5 3 :=
    ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,val⟩
  have two : (2:K)≠0 := by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2:k))
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E (fiveTernary_freePlane_descends E (by decide) two M.independent)
  obtain ⟨A,S,free,transverse⟩ := fullRationalEndpointBlocks E e dirs
  obtain ⟨_,h,g,_,form,agree⟩ := rationalEndpointDirections_model E e dirs
  let A₀ := A.toLinearMap.toMatrix'
  let S₀ := S.toLinearMap.toMatrix'
  have reg {r : ℕ} (T : Vec K r ≃ₗ[K] Vec K r) : IsUnit T.toLinearMap.toMatrix'.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp (fun u v eq ↦
      T.injective (by simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap] using eq)))
  obtain ⟨N',_,values,_⟩ := M.changeBlocks A₀ 0 S₀ (reg A) (reg S)
  let Q := N'.outputs
  have homQ : ∀ i,(Q i).IsHomogeneous 2 := N'.quadratic
  have indQ : LinearIndependent K Q := N'.independent
  have extAxis (i : Fin 5) : extendVec φ (Pi.single i (1:k))=Pi.single i 1 := by
    funext j;simp [extendVec,Pi.single_apply,apply_ite]
  have lift (x : Vec k 3) (i : Fin 5) : φ (h x i)=eval (extendVec φ x) (Q i) := by
    have ha := free (Pi.single i 1)
    rw [extAxis] at ha
    have hb := transverse x
    have eq := agree x i
    change φ (h x i)=dot (E.frame (extendVec φ (e.symm (Pi.single i 1,0)))).1
      (fun j ↦ eval (E.frame (extendVec φ (e.symm (0,x)))).2 (M.outputs j)) at eq
    rw [ha,hb] at eq
    rw [eq]
    change dot (A (Pi.single i 1)) (M.mapValue (S (extendVec φ x)))=N'.mapValue (extendVec φ x) i
    rw [values]
    simp only [S₀,LinearMap.toMatrix'_mulVec,LinearEquiv.coe_toLinearMap]
    rfl
  let q (i) := readTernaryQuadratic (fun x ↦ h x i)
  have over (i) : geometric (q i)=Q i := readTernaryQuadratic_geometric _ _ (homQ i) (fun x ↦ lift x i)
  have ind : LinearIndependent k q := by
    rw [Fintype.linearIndependent_iff] at indQ ⊢
    intro c zer i
    apply φ.injective
    rw [map_zero]
    apply indQ (fun j ↦ φ (c j)) _ i
    simpa only [←over,smul_eq_C_mul,map_sum,map_mul,map_C,geometric,map_zero,φ] using congrArg (map φ) zer
  let R := e.symm.toLinearMap.comp (LinearMap.inr k (Vec k 5) (Vec k 3))
  let G := linearPullback R F
  have cubic : G.IsHomogeneous 3 := homogeneous_linearPullback R hom
  let H : NormalForms k 3 5 := ⟨q,fun _ ↦ readTernaryQuadratic_hom _,ind,G,cubic⟩
  let N : NormalForms K 3 5 := ⟨Q,homQ,indQ,geometric G,cubic.map φ⟩
  refine ⟨e,H,N,fun i ↦ (over i).symm,?_⟩
  intro a x
  have v : H.mapValue x=h x := funext fun i ↦ φ.injective ((MvPolynomial.map_eval φ x (q i)).trans
    ((congrArg (eval _) (over i)).trans (lift x i).symm))
  have resid : eval x H.residual=g x := by
    rw [show H.residual=linearPullback R F from rfl,eval_linearPullback]
    change eval (e.symm (0,x)) F=g x
    simpa only [show dot (0:Vec k 5) (h x)=0 from zero_dotProduct _,zero_add] using form 0 x
  rw [v,resid]
  exact form a x

end DimensionGrowth
