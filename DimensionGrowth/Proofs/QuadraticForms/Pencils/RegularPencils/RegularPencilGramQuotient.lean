/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGramFrame
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import Mathlib.Algebra.MvPolynomial.Funext

/-! Regularity of the Gram determinant on the original normal quotient.
The nonsingular member may be geometric. The determinant and its
factorization through any rational normal frame are defined over K. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n b : ℕ}

omit [CharZero k] in
private theorem gram_matrix_pair (J : Matrix (Fin n) (Fin b) k) (Q : Mat k n) (x y : Vec k b) :
    x ⬝ᵥ (Jᵀ*Q*J) *ᵥ y=(J *ᵥ x) ⬝ᵥ Q *ᵥ (J *ᵥ y) := by
  rw [←mulVec_mulVec,←mulVec_mulVec,Matrix.dotProduct_mulVec x Jᵀ,vecMul_transpose]

namespace PencilRadicalFrame

/-- Over a field of presentation, each normal value gives the same
matrix on the chosen quotient. A member with exactly the common
radical gives an invertible matrix in every such frame. -/
theorem model_gram {m : ℕ} (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3)
    (R : Vec k n →ₗ[k] (Vec k m × Vec k 2)) (onto : Function.Surjective R)
    (values : ∀ v, eval v F=quad (P.matrix (R v).2) (R v).1 +
      dot (fun i ↦ eval (R v).2 (P.b i)) (R v).1 + eval (R v).2 P.C)
    {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b)
    (tangent : S=((LinearMap.snd k (Vec k m) (Vec k 2)).comp R).ker)
    (radical : A=pencilTangentRadical F S)
    (t : Vec k 2) (regular : (P.matrix t).mulVecLin.ker=P.commonRadical) :
    (∃ v, (E.Jᵀ*hessian F v*E.J).det≠0) ∧
      ∀ v w : Vec k n, v-w∈S → E.Jᵀ*hessian F v*E.J=E.Jᵀ*hessian F w*E.J := by
  have normal {x : Vec k n} (hx : x∈S) : (R x).2=0 := by rwa [tangent] at hx
  have pair (v x y : Vec k n) (hx : x∈S) (hy : y∈S) :
      x ⬝ᵥ hessian F v *ᵥ y=2*((R x).1 ⬝ᵥ (P.matrix (R v).2) *ᵥ (R y).1) :=
    (cubicMixedPolar_hessian hom ..).symm.trans (P.model_mixedPolar hom R values v x y (normal hx) (normal hy))
  constructor
  · obtain ⟨v,hv⟩ := onto (0,t)
    refine ⟨v,?_⟩
    let G := E.Jᵀ*hessian F v*E.J
    have inj : Function.Injective G.mulVec := by
      change Function.Injective G.mulVecLin
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro z hz
      have zero : G *ᵥ z=0 := hz
      let y := E.J *ᵥ z
      have hy : y∈S := E.lifted_mem z
      have ky : (R y).1∈(P.matrix t).mulVecLin.ker := by
        change (P.matrix t) *ᵥ (R y).1=0
        funext i
        obtain ⟨x,hx⟩ := onto (Pi.single i 1,0)
        have sx : x∈S := tangent ▸ (show (R x).2=0 from congrArg Prod.snd hx)
        have p := (pair v x y sx hy).symm.trans (E.gram_pair hom radical.le v x y sx hy)
        rw [hv,hx,single_one_dotProduct,show E.B *ᵥ y=z from E.lift_section z,zero,dotProduct_zero] at p
        exact (mul_eq_zero.mp p).resolve_left (by norm_num)
      have ay : y∈A := by
        rw [radical,tangent,P.tangentRadical_preimage hom R onto values]
        exact ⟨regular ▸ ky,normal hy⟩
      have hit : (fromRows E.W E.B) *ᵥ y=0 := by rwa [←E.radical] at ay
      rw [fromRows_mulVec,show E.B *ᵥ y=z from E.lift_section z] at hit
      exact funext (fun j ↦ congrFun hit (.inr j))
    exact (Matrix.mulVec_injective_iff_isUnit.mp inj).map Matrix.detMonoidHom |>.ne_zero
  · intro v w hit
    have same : (R v).2=(R w).2 := sub_eq_zero.mp (by simpa only [map_sub,Prod.snd_sub] using normal hit)
    ext i j
    let e (i : Fin b) : Vec k b := Pi.single i 1
    have val (v : Vec k n) :
        (E.Jᵀ*hessian F v*E.J) i j=2*((R (E.J *ᵥ e i)).1 ⬝ᵥ (P.matrix (R v).2) *ᵥ (R (E.J *ᵥ e j)).1) := by
      have eq := (gram_matrix_pair E.J (hessian F v) (e i) (e j)).trans
        (pair v _ _ (E.lifted_mem _) (E.lifted_mem _))
      simpa only [e,single_one_dotProduct,mulVec_single_one,col_apply] using eq
    rw [val v,val w,same]

end PencilRadicalFrame

/-- The rational determinant is nonzero and constant on cosets of S,
although the input pencil and its regular parameter are geometric. -/
theorem sixActive_gramDet {F : Poly k n} (hom : F.IsHomogeneous 3) (model : pencilCase F 6 sixActiveRadical)
    {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b) (sd : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S)) :
    (pencilGramMatrix F E.J).det≠0 ∧ ∀ v w : Vec k n, v-w∈S →
      eval v (pencilGramMatrix F E.J).det=eval w (pencilGramMatrix F E.J).det := by
  let ι := algebraMap k (Alg k)
  obtain ⟨P,eff,⟨R,onto,values⟩,minimum,active⟩ := model
  obtain ⟨_,_,unique⟩ := P.six_activeSpace_original R onto values ((effective_baseChange F).trans eff) minimum active
  have tangent := unique (baseSpace S) (by rw [baseSpace_finrank,sd]) van
  obtain ⟨t,_,regular,_⟩ := active
  have geom := E.geometricFrame.model_gram P (hom.map ι) R onto values tangent desc t regular
  let D := (pencilGramMatrix F E.J).det
  have evalUp (v : Vec (Alg k) n) :
      eval v (map ι D)=(E.geometricFrame.Jᵀ*hessian (geometric F) v*E.geometricFrame.J).det := by
    rw [show map ι D=(pencilGramMatrix (geometric F) (E.J.map ι)).det from pencilGramDet_map ι F E.J,
      RingHom.map_det,RingHom.mapMatrix_apply,pencilGramMatrix_eval]
    rfl
  constructor
  · obtain ⟨v,nz⟩ := geom.1
    intro zero
    exact nz ((evalUp v).symm.trans (by rw [show D=0 from zero,map_zero,map_zero]))
  · intro v w hit
    apply ι.injective
    rw [MvPolynomial.map_eval,MvPolynomial.map_eval]
    change eval (ι ∘ v) (map ι D)=eval (ι ∘ w) (map ι D)
    rw [evalUp,evalUp]
    apply congrArg Matrix.det
    apply geom.2
    have h : extendVec ι (v-w)∈baseSpace S := Submodule.subset_span ⟨v-w,hit,rfl⟩
    convert h using 1
    ext i
    exact (map_sub ι (v i) (w i)).symm

/-- Every surjective choice of rational normal coordinates realizes the
same original polynomial as a pullback of a homogeneous binary form. -/
theorem homogeneousQuotient_on_cosets {d : ℕ} (D : Poly k n) (hom : D.IsHomogeneous d)
    (L : Vec k n →ₗ[k] Vec k 2) (onto : Function.Surjective L)
    (invariant : ∀ v w : Vec k n, v-w∈L.ker → eval v D=eval w D) :
    ∃ g : Poly k 2, g.IsHomogeneous d ∧ D=linearPullback L g := by
  obtain ⟨J,hJ⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  refine ⟨linearPullback J D,homogeneous_linearPullback J hom,?_⟩
  apply MvPolynomial.funext
  intro x
  rw [eval_linearPullback,eval_linearPullback]
  exact invariant _ _ (LinearMap.mem_ker.mpr (by rw [map_sub,show L (J (L x))=L x from DFunLike.congr_fun hJ _,sub_self]))

end DimensionGrowth
