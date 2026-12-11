/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilHessianLimit
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldPencilRankSix
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianWitness
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.NormalFrameProjection
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A cubic with an ordinary regular pencil on m tangent variables
has an (m+2)-dimensional nonsingular Hessian minor in the original coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Lift the tangent vectors and two normal directions through the given
surjective presentation. An isotropic vector of the invertible member
with a nonzero value for the other member detects a full effective minor. -/
theorem Pencil.regular_fullHessian_allWidths {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n m : ℕ}
    (P : Pencil k m) {F : Poly k n} (hom : F.IsHomogeneous 3) (model : P.hasModel F)
    (minimum : P.minRank 3) (regular : P.regular) : ∃ z,m+2≤(hessian F z).rank := by
  classical
  obtain ⟨p,unit⟩ := regular
  have nonzero : (![1,0] : Vec k 2) ≠ 0 := by
    intro zero
    simpa using congrFun zero 0
  have width : 3≤m := (minimum _ nonzero).trans (Matrix.rank_le_width _)
  have large : 3≤(P.matrix p).rank := by simpa only [rank_of_det_ne_zero unit,Fintype.card_fin] using width
  obtain ⟨u,x,iso,cross⟩ : ∃ (u : Vec k 2) (x : Vec k m), quad (P.matrix p) x=0 ∧ quad (P.matrix u) x≠0 := by
    by_contra! vanish
    exact P.level_nonconstant minimum p large 0 (fun u ↦ ⟨0,fun x hx ↦ vanish u x hx⟩)
  obtain ⟨R,onto,values⟩ := model
  obtain ⟨J,right⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (v) : R (J v)=v := LinearMap.congr_fun right v
  let L (w : Vec k m) := J (w,0)
  let N (w : Vec k 2) := J (0,w)
  let e (i : Fin m) : Vec k m := Pi.single i 1
  let par : Fin 2 → Vec k 2 := ![p,u]
  let U : Matrix (Fin m ⊕ Fin 2) (Fin n) k := Matrix.of (Sum.elim (L ∘ e) (N ∘ par))
  let A := (2:k) • P.matrix p
  let B : Matrix (Fin m) (Fin 2) k := Matrix.of fun i j ↦ 2*((P.matrix (par j)) *ᵥ x) i
  have sym : A.IsSymm := ((P.sym₀.smul _).add (P.sym₁.smul _)).smul _
  have detA : A.det≠0 := by rw [show A=(2:k) • P.matrix p from rfl,det_smul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) unit
  have first : B.col 0=A *ᵥ x := by rw [show A=(2:k) • P.matrix p from rfl,smul_mulVec]; rfl
  have diagonal (i : Fin 2) : x ⬝ᵥ B.col i=2*quad (P.matrix (par i)) x := by
    change x ⬝ᵥ ((2:k) • ((P.matrix (par i)) *ᵥ x))=_
    rw [dotProduct_smul,smul_eq_mul]; rfl
  have pair (z : Vec k n) (a b : Vec k m) :
      L a ⬝ᵥ hessian F z *ᵥ L b=2*(a ⬝ᵥ (P.matrix (R z).2) *ᵥ b) :=
    P.tangentLift_pair hom R values J split z a b
  have entry (H : Mat k n) (i j) : (U*H*Uᵀ) i j=U i ⬝ᵥ H *ᵥ U j := by rw [dotProduct_mulVec]; rfl
  have upper (i : Fin m) (j : Fin 2) :
      (U*hessian F (L x)*Uᵀ) (.inl i) (.inr j)=B i j := by
    rw [entry]
    change L (e i) ⬝ᵥ hessian F (L x) *ᵥ N (par j)=_
    rw [cubicHessian_mul_swap hom,pair,show R (N (par j))=(0,par j) from split _,single_one_dotProduct]
    rfl
  obtain ⟨s,_,rank⟩ := isotropic_bordered_rankGain (hessian F (L x)) (hessian F (N p)) U A B sym detA x first
    (by rw [diagonal]; change 2*quad (P.matrix p) x=0; rw [iso,mul_zero])
    (by rw [diagonal]; exact mul_ne_zero (by norm_num) cross)
    (fun i j ↦ by
      rw [entry]
      change L (e i) ⬝ᵥ hessian F (L x) *ᵥ L (e j)=0
      rw [pair,show R (L x)=(x,0) from split _]; simp [Pencil.matrix])
    (fun i j ↦ by
      rw [entry]
      change L (e i) ⬝ᵥ hessian F (N p) *ᵥ L (e j)=_
      rw [pair,show R (N p)=(0,p) from split _,single_one_dotProduct,mulVec_single_one]
      rfl) upper
    (fun i j ↦ (entry _ _ _).trans (((hessian_isSymm F _).dotProduct_mulVec_comm).trans
      ((entry _ _ _).symm.trans (upper i j))))
  refine ⟨L x+s • N p,?_⟩
  simpa only [←cubicHessianMap_apply hom,map_add,map_smul] using rank

/-- The six-variable entry used by the `Claim.sixVariableRegularPencil` estimate. -/
theorem Pencil.regular_fullHessian {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}
    (P : Pencil k 6) {F : Poly k n} (hom : F.IsHomogeneous 3) (model : P.hasModel F)
    (minimum : P.minRank 3) (regular : P.regular) : ∃ z,8≤(hessian F z).rank :=
  P.regular_fullHessian_allWidths hom model minimum regular

/-- The geometric witness for `Claim.sixVariableRegularPencil` is measured on the original cubic,
in every original dimension and with an arbitrary vertex. -/
theorem regularPencil_originalHessian {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (pencil : pencilCase F 6 Pencil.regular) :
    ∃ x,8≤(hessian (geometric F) x).rank := by
  obtain ⟨P,_,model,minimum,regular⟩ := pencil
  exact P.regular_fullHessian (hom.map _) model minimum regular

/-- A nonzero geometric Hessian minor of order r already occurs on the
original ground-field grid with coordinates 0 through r. -/
theorem cubicHessian_gridWitness {K : Type} [Field K] [CharZero K] {n r : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (witness : ∃ x, r ≤ (hessian (geometric F) x).rank) :
    ∃ v : Fin n → Fin (r+1), r ≤ (hessian F (fun i ↦ ((v i).val : K))).rank := by
  obtain ⟨x,rank⟩ := witness
  obtain ⟨y,ground⟩ := hessianRank_groundWitness (algebraMap K (Alg K)) F x rank
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor _ _).mp ground
  let D : Mat (Poly K n) r := Matrix.of fun i j ↦ pderiv (a i) (pderiv (b j) F)
  have dh : D.det.IsHomogeneous r := detHom D (fun i j ↦
    (show (pderiv (b j) F).IsHomogeneous 2 from hom.pderiv).pderiv)
  have value (z : Vec K n) : eval z D.det=((hessian F z).submatrix a b).det := (eval z).map_det D
  have nz : D.det≠0 := fun zero ↦ minor ((value y).symm.trans (zero ▸ map_zero _))
  obtain ⟨v,hit⟩ := boundedPolynomialValue D.det nz dh.totalDegree_le
  let z : Vec K n := fun i ↦ ((v i).val : K)
  exact ⟨v,(flagFrame_rank_iff_minor _ _).mpr ⟨a,b,fun zero ↦ hit ((value z).trans zero)⟩⟩

/-- A ground-field point of rank exactly eight can be chosen from the
fixed grid with coordinates 0 through 8, independently of the cubic. -/
theorem regularPencil_gridHessian {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (hom : F.IsHomogeneous 3) (pencil : pencilCase F 6 Pencil.regular) :
    ∃ v : Fin n → Fin 9, (hessian F (fun i ↦ ((v i).val : K))).rank=8 := by
  obtain ⟨v,high⟩ := cubicHessian_gridWitness hom (regularPencil_originalHessian hom pencil)
  exact ⟨v,((hessianRank_le_effective hom _).trans_eq pencil.choose_spec.1).antisymm high⟩

end DimensionGrowth
