/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilHeavyRootRanks
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilHeavyNormal
import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilPolarWeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavyHessian
import Mathlib.Algebra.MvPolynomial.Funext

/-! Ranks of the two rational Gram matrices at the distinguished
hyperplane. The geometric minimum-rank hypothesis is transferred to
the original normal directions and the same rational quotient frame. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n b : ℕ}

def pencilGramAt (F : Poly k n) (J : Matrix (Fin n) (Fin b) k) (v : Vec k n) : Mat k b :=
  Jᵀ*hessian F v*J

/-- Every ground-field normal outside the tangent subspace retains
the geometric pencil's lower rank in the Gram frame. -/
theorem sixActive_gramMinimum {F : Poly k n} (hom : F.IsHomogeneous 3) (model : pencilCase F 6 sixActiveRadical)
    {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b) (sd : finrank k S+2=n)
    (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S))
    (v : Vec k n) (out : v∉S) : 3≤(pencilGramAt F E.J v).rank := by
  classical
  let L := Alg k
  let ι := algebraMap k L
  obtain ⟨P,eff,⟨R,onto,values⟩,minimum,act⟩ := model
  obtain ⟨_,_,unique⟩ := P.six_activeSpace_original R onto values ((effective_baseChange F).trans eff) minimum act
  let T := ((LinearMap.snd L (Vec L 6) (Vec L 2)).comp R).ker
  have tangent : baseSpace S=T := unique (baseSpace S) (by rw [baseSpace_finrank,sd]) van
  let w := extendVec ι v
  have nw : (R w).2≠0 := by
    intro z
    have mem : w∈baseSpace S := tangent ▸ (show w∈T from z)
    have down : v∈planeFieldPoints k (baseSpace S) := mem
    exact out ((planeFieldPoints_extension (L:=L) S) ▸ down)
  choose x hx using fun i : Fin 6 ↦ onto (Pi.single i 1,0)
  have inside (i) : x i∈baseSpace S := tangent ▸ (show x i∈T from congrArg Prod.snd (hx i))
  let G := pencilGramAt (geometric F) E.geometricFrame.J w
  let D : Matrix (Fin b) (Fin 6) L := Matrix.of fun i j ↦ (E.geometricFrame.B *ᵥ x j) i
  have block : Dᵀ*G*D=(2:L) • P.matrix (R w).2 := by
    ext i j
    have eq := (E.geometricFrame.gram_pair (hom.map ι) desc.le w (x i) (x j) (inside i) (inside j)).symm.trans
      ((cubicMixedPolar_hessian (hom.map ι) w (x i) (x j)).symm.trans
        (P.model_mixedPolar (hom.map ι) R values w (x i) (x j) (congrArg Prod.snd (hx i)) (congrArg Prod.snd (hx j))))
    rw [hx i,hx j,single_one_dotProduct,mulVec_single_one] at eq
    rw [Matrix.dotProduct_mulVec] at eq
    exact eq
  have lower := (rank_mul_le_left (Dᵀ*G) D).trans (rank_mul_le_right Dᵀ G)
  rw [block,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2:L)≠0))] at lower
  have matrix : hessian (geometric F) w=(hessian F v).map ι := Matrix.ext (hessianSamples_map ι F v)
  have baseG : G=(pencilGramAt F E.J v).map ι := by
    simp only [G,pencilGramAt,matrix,Matrix.map_mul]
    rfl
  obtain ⟨p,q,rank⟩ := (flagFrame_rank_iff_minor G 3).mp ((minimum _ nw).trans lower)
  rw [baseG] at rank
  refine (flagFrame_rank_iff_minor _ _).mpr ⟨p,q,?_⟩
  intro zero
  exact rank (((ι.map_det ((pencilGramAt F E.J v).submatrix p q)).symm).trans ((congrArg ι zero).trans ι.map_zero))

/-- The original linear factor specializes on v+tw to a multiple
of t. Multiplicity is retained on the entire affine pencil. -/
theorem pencilGramAt_rootOrder {F : Poly k n} (hom : F.IsHomogeneous 3)
    (J : Matrix (Fin n) (Fin b) k) (a v w : Vec k n) (hv : a ⬝ᵥ v=0) (q : ℕ)
    (heavy : (linForm a)^q∣(pencilGramMatrix F J).det) :
    (X (0:Fin 1))^q∣affinePencilDet (pencilGramAt F J v) (pencilGramAt F J w) := by
  let f : Poly k n →ₐ[k] Poly k 1 := aeval (fun i ↦ C (v i)+X 0*C (w i))
  have ev (P : Poly k n) (s : Vec k 1) : eval s (f P)=eval (v+s 0 • w) P := by
    change aeval (R:=k) s (aeval _ P)=aeval (R:=k) (v+s 0 • w) P
    rw [comp_aeval_apply]
    have coords : (fun i ↦ aeval (R:=k) s (C (v i)+X 0*C (w i)))=v+s 0 • w := by
      funext i
      simp [Pi.smul_apply]
    rw [coords]
  have lin : f (linForm a)=X 0*C (a ⬝ᵥ w) := by
    apply MvPolynomial.funext
    intro s
    rw [ev,show eval (v+s 0 • w) (linForm a)=a ⬝ᵥ (v+s 0 • w) by simp [linForm,dotProduct],
      dotProduct_add,dotProduct_smul,hv,zero_add,map_mul,eval_X,eval_C,smul_eq_mul]
  have det : f (pencilGramMatrix F J).det=affinePencilDet (pencilGramAt F J v) (pencilGramAt F J w) := by
    apply MvPolynomial.funext
    intro s
    rw [ev,RingHom.map_det,RingHom.mapMatrix_apply,pencilGramMatrix_eval,affinePencilDet_eval]
    have add : hessian F (v+s 0 • w)=hessian F v+s 0 • hessian F w := by
      simp only [←cubicHessianMap_apply hom,map_add,map_smul]
    simp only [pencilGramAt,add,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  obtain ⟨h,hq⟩ := heavy
  refine ⟨(C (a ⬝ᵥ w))^q*f h,?_⟩
  rw [←det,hq,map_mul,map_pow,lin,mul_pow,mul_assoc]

/-- For every original tangent-normal direction in H/S, and every choice of the second member, the
two ranks are among the four rows of the regular quotient count in eight effective variables. In
particular the higher order forces a second radical. -/
theorem sixActive_heavyRootRanks {F : Poly k n} (hom : F.IsHomogeneous 3)
    (model : pencilCase F 6 sixActiveRadical) {S A : Submodule k (Vec k n)} (E : PencilRadicalFrame S A b)
    (sd : finrank k S+2=n) (van : ∀ x∈baseSpace S, eval x (geometric F)=0)
    (desc : baseSpace A=pencilTangentRadical (geometric F) (baseSpace S)) (size : b=4 ∨ b=5)
    (a v w : Vec k n) (hv : a ⬝ᵥ v=0) (out : v∉S) (heavy : (linForm a)^(b-1)∣(pencilGramMatrix F E.J).det) :
    let M := pencilGramAt F E.J v
    let N := pencilGramAt F E.J w
    let s := finrank k M.mulVecLin.ker-finrank k (restrictedMatrixRadical N M.mulVecLin.ker)
    (b=4 ∧ M.rank=3 ∧ s=0) ∨ (b=5 ∧ ((M.rank=4 ∧ s=0) ∨ (M.rank=3 ∧ (s=0 ∨ s=1)))) := by
  intro M N
  have sym : M.IsSymm := by
    change (E.Jᵀ*hessian F v*E.J)ᵀ=E.Jᵀ*hessian F v*E.J
    rw [transpose_mul,transpose_mul,transpose_transpose,(hessian_isSymm F v).eq,Matrix.mul_assoc]
  exact symmetricPencil_heavyRoot_ranks M N sym size (sixActive_gramMinimum hom model E sd van desc v out)
    (pencilGramAt_rootOrder hom E.J a v w hv _ heavy)

end DimensionGrowth
