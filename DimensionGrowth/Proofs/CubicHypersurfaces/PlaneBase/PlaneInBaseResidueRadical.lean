/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseBoundaryHessian
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.RestrictedHessianRankExtension
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilGramFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.GeometricHessianSamples
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! The transverse Hessian radical on the original finite-field
boundary vertex, for every ground presentation of that boundary. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The restricted radical has dimension m+1 over the original field,
at every actual point outside the geometric marked hyperplane. -/
theorem planeBase_residueBoundaryRadical {k : Type} [Field k] [Fintype k] {m : ℕ} {F : Poly k 8}
    (char : 3<ringChar k) (hom : F.IsHomogeneous 3) (shape : geomNormal F 4 4 fun M ↦ containsPlane M.base)
    (C : Poly k m) (hC : C.IsHomogeneous 3) (essential : effective C=m)
    (Y : Module.Dual k (Vec k 8)) (Z : Vec k 8 →ₗ[k] Vec k m) (independent : Function.Surjective (Y.prod Z))
    (D : Poly k 8) (eq : F=linearPullback Z C+functionalPolynomial Y*D)
    (marked : ∀ x,x∈baseSpace Y.ker ↔ (hessian (geometric F) x).rank≤5)
    (outside : ∀ x,x∉baseSpace Y.ker → (hessian (geometric F) x).rank=8)
    (p : Vec k 8) (live : Y p≠0) :
    (hessian F p).rank=8 ∧ finrank k (restrictedMatrixRadical (hessian F p) (Y.prod Z).ker)=m+1 := by
  let K := Alg k
  let ι := algebraMap k K
  have high := char.trans_eq (Algebra.ringChar_eq k K)
  let : NeZero (2:K) := ⟨fun zero ↦ (show 2<ringChar K by omega).not_ge (Nat.le_of_dvd (by decide)
    ((ringChar.spec K 2).mp (by simpa using zero)))⟩
  let a := (dotProductEquiv k (Fin 8)).symm Y
  let y' := dotProductEquiv K (Fin 8) (extendVec ι a)
  let z' := (Z.toMatrix'.map ι).mulVecLin
  have read (x) : a ⬝ᵥ x=Y x := DFunLike.congr_fun ((dotProductEquiv k (Fin 8)).apply_symm_apply Y) x
  have nz : a≠0 := fun zero ↦ live (by rw [←read,zero,zero_dotProduct])
  have hyper : baseSpace Y.ker=y'.ker := by
    rw [←show dotProductEquiv k (Fin 8) a=Y from (dotProductEquiv k _).apply_symm_apply Y]
    exact normalKernel_baseChange nz
  let W : Matrix (Option (Fin m)) (Fin 8) k := fun i ↦ i.elim a Z.toMatrix'.row
  have first (x) : (W *ᵥ x) none=Y x := read x
  have other (x) (i) : (W *ᵥ x) (some i)=Z x i := congrFun (Z.toMatrix'_mulVec x) i
  have onto : Function.Surjective W.mulVec := by
    intro w
    obtain ⟨x,hx⟩ := independent (w none,fun i ↦ w (some i))
    exact ⟨x,funext fun i ↦ by cases i with
      | none => exact (first x).trans (congrArg Prod.fst hx)
      | some i => exact (other x i).trans (congrFun (congrArg Prod.snd hx) i)⟩
  obtain ⟨T,inv⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
  have onto' : Function.Surjective (W.map ι).mulVec := Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
    ⟨T.map ι,by rw [←Matrix.map_mul,inv,Matrix.map_one _ ι.map_zero ι.map_one]⟩
  have first' (x) : ((W.map ι) *ᵥ x) none=y' x := rfl
  have other' (x) (i) : ((W.map ι) *ᵥ x) (some i)=z' x i := rfl
  have ind' : Function.Surjective (y'.prod z') := by
    rintro ⟨c,w⟩
    obtain ⟨x,hx⟩ := onto' (fun i ↦ i.elim c w)
    exact ⟨x,Prod.ext ((first' x).symm.trans (congrFun hx none))
      (funext fun i ↦ (other' x i).symm.trans (congrFun hx (some i)))⟩
  have kernel : W.mulVecLin.ker=(Y.prod Z).ker := by
    ext x
    constructor
    · intro h
      have zero : W *ᵥ x=0 := h
      exact Prod.ext ((first x).symm.trans (congrFun zero none)) (funext fun i ↦ (other x i).symm.trans (congrFun zero (some i)))
    · intro h
      have zero : (Y.prod Z) x=0 := h
      exact funext fun i ↦ by cases i with
        | none => exact (first x).trans (congrArg Prod.fst zero)
        | some i => exact (other x i).trans (congrFun (congrArg Prod.snd zero) i)
  have kernel' : (W.map ι).mulVecLin.ker=(y'.prod z').ker := by
    ext x
    constructor
    · intro h
      have zero : (W.map ι) *ᵥ x=0 := h
      exact Prod.ext ((first' x).symm.trans (congrFun zero none)) (funext fun i ↦ (other' x i).symm.trans (congrFun zero (some i)))
    · intro h
      have zero : (y'.prod z') x=0 := h
      exact funext fun i ↦ by cases i with
        | none => exact (first' x).trans (congrArg Prod.fst zero)
        | some i => exact (other' x i).trans (congrFun (congrArg Prod.snd zero) i)
  have descent : baseSpace (Y.prod Z).ker=(y'.prod z').ker := by rw [←kernel,←kernel'];exact fullMatrix_baseSpace_kernel W onto
  have lin (x) : eval x (geometric (functionalPolynomial Y))=y' x := by
    have row i : Y (Pi.single i 1)=a i := by rw [←read,dotProduct_single_one]
    simp [geometric,functionalPolynomial,linForm,y',extendVec,row,dotProduct,ι,K]
  have restrict (x) (hx : y' x=0) : eval x (geometric F)=eval (z' x) (geometric C) := by
    rw [eq,geometric,map_add,map_mul,map_add,map_mul]
    change eval x (geometric (linearPullback Z C))+eval x (geometric (functionalPolynomial Y))*_=_
    rw [show geometric (linearPullback Z C)=linearPullback z' (geometric C) from linearPullback_baseChange ι Z C,
      eval_linearPullback,lin,hx,zero_mul,add_zero]
  obtain ⟨M,⟨L,sur,form⟩,plane⟩ := shape
  obtain ⟨y,e,ny,values⟩ := (quaternaryPlaneBase_fullSystem M).mp plane
  obtain ⟨H,_,cut,lo,hi⟩ := planeBase_hessianRanks (geometric F) (hom.map _) M L sur form y e ny values
  have same (x) : y' x=0 ↔ y (L x).2=0 := by
    change x∈y'.ker ↔ _
    rw [←hyper,marked,←cut]
    exact ⟨fun small ↦ Classical.byContradiction fun off ↦ by rw [hi x off] at small;omega,lo x⟩
  let P := extendVec ι p
  have off : P∉baseSpace Y.ker := by
    rw [hyper]
    change ¬ (∑ i,ι (a i)*ι (p i))=0
    simp only [←map_mul,←map_sum]
    exact (map_ne_zero ι).mpr ((read p).trans_ne live)
  have eff : effective (geometric C)=m := (effective_baseChange (E:=K) C).trans essential
  have geo := planeBase_boundaryHessianRadical (hom.map _) M L sur form y (fun z hz ↦ by rw [values,hz,zero_smul])
    (geometric C) (hC.map _) eff y' z' ind' same restrict P (outside P off)
  have matrix : hessian (geometric F) P=(hessian F p).map ι := Matrix.ext (hessianSamples_map ι F p)
  have rank := outside P off
  rw [matrix] at rank
  obtain ⟨r,c,minor⟩ := (flagFrame_rank_iff_minor _ 8).mp rank.ge
  refine ⟨le_antisymm (by simpa using (hessian F p).rank_le_card_width) ((flagFrame_rank_iff_minor _ 8).mpr ⟨r,c,?_⟩),?_⟩
  · exact fun zero ↦ minor ((ι.map_det _).symm.trans ((congrArg ι zero).trans ι.map_zero))
  rw [restrictedMatrixRadical_finrank_baseChange,descent,←matrix]
  exact geo

end DimensionGrowth
