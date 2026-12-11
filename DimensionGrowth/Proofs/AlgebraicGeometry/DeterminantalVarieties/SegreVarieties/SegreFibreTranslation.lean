/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryResidualHessianCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Cones.AffineCubicClosure
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import Mathlib.Algebra.MvPolynomial.Funext

/-! Subtract the restriction of a cubic to a ground-field linear
section of its four normal coordinates. The resulting ground-field
cubic is a pure rank-one determinant section. Points in each occupied
fibre translate to its zero set without changing the normal coordinates. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private def segrePlane (k : Type) [Field k] : Vec k 3 →ₗ[k] (Vec k 4 × Vec k 4) :=
  let e (i : Fin 3) : Vec k 3 →ₗ[k] k := LinearMap.proj i
  (LinearMap.pi ![e 0+e 1,0,0,e 2]).prod (LinearMap.pi ![e 0,e 2,e 1,e 2])

/-- A pure Segre trilinear cubic has a smooth ternary section even
when the given presentation has additional vertex coordinates. -/
theorem trilinearFour_irreducible {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3)
    (form : presents F (fun z : Vec k 4 × Vec k 4 ↦ dot z.1 (segreFourValues z.2))) : Irreducible F := by
  obtain ⟨L,onto,values⟩ := form
  obtain ⟨R,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let J := R.comp (segrePlane k)
  let G : Poly k 3 := (X 0+X 1)*X 0*X 1+X 2^3
  have eq : linearPullback J F=G := MvPolynomial.funext fun z ↦ by
    have image : L (J z)=segrePlane k z := LinearMap.congr_fun inv _
    rw [eval_linearPullback,values,image]
    simp [G,segrePlane,segreFourValues,dot,Fin.sum_univ_four]
    ring
  apply cubic_irreducible_of_linearSection J hom
  rw [eq]
  apply smoothTernaryCubic_irreducible (eq ▸ homogeneous_linearPullback J hom)
  intro x hx
  have row (j) := hx.2 j
  have first : x 1*(2*x 0+x 1)=0 := by
    have h := row 0
    simp [G,pderiv_X,-mul_eq_zero] at h
    linear_combination h
  have second : x 0*(x 0+2*x 1)=0 := by
    have h := row 1
    simp [G,pderiv_X,-mul_eq_zero] at h
    linear_combination h
  have third : x 2=0 := by
    have h := row 2
    simpa [G,pderiv_X] using h
  change x=0
  have axes : x 0=0 ∧ x 1=0 := by
    rcases mul_eq_zero.mp first with h | h <;> rcases mul_eq_zero.mp second with g | g
    · exact ⟨g,h⟩
    · exact ⟨by linear_combination g-2*h,h⟩
    · exact ⟨g,by linear_combination h-2*g⟩
    · exact ⟨by linear_combination (2*h-g)/3,by linear_combination (2*g-h)/3⟩
  funext i
  fin_cases i <;> first | exact axes.1 | exact axes.2 | exact third

/-- A retraction onto the normal quotient of a Segre system. Both
conditions are checked on the geometric frame; the endomorphism
itself is defined over the original ground field. -/
structure SegreFibreSection {K : Type} [Field K] {n : ℕ} (F : Poly K n) where
  sectionMap : Vec K n →ₗ[K] Vec K n
  frame : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)
  onto : Function.Surjective frame
  residual : Poly (Alg K) 4
  values : ∀ x,eval x (geometric F)=dot (frame x).1 (segreFourValues (frame x).2)+eval (frame x).2 residual
  normal : ∀ x,(frame ((sectionMap.toMatrix'.map (algebraMap K (Alg K))).mulVecLin x)).2=(frame x).2
  kills : ∀ x,(frame x).2=0 → (sectionMap.toMatrix'.map (algebraMap K (Alg K))).mulVecLin x=0

namespace SegreFibreSection
variable {K : Type} [Field K] {n : ℕ} {F : Poly K n}

@[expose] def pure (D : SegreFibreSection F) : Poly K n := F-linearPullback D.sectionMap F

private abbrev liftSection (D : SegreFibreSection F) :=
  (D.sectionMap.toMatrix'.map (algebraMap K (Alg K))).mulVecLin

private theorem descends (D : SegreFibreSection F) (x : Vec K n) :
    D.liftSection (extendVec (algebraMap K (Alg K)) x)=extendVec (algebraMap K (Alg K)) (D.sectionMap x) :=
  geometricQuotient_extendVec _ _

private theorem sameSection (D : SegreFibreSection F) {x y : Vec (Alg K) n}
    (h : (D.frame x).2=(D.frame y).2) : D.liftSection x=D.liftSection y := by
  have all := D.kills (x-y) (by rw [map_sub,Prod.snd_sub,h,sub_self])
  exact sub_eq_zero.mp ((D.liftSection.map_sub ..).symm.trans all)

private theorem pure_value (D : SegreFibreSection F) (x : Vec (Alg K) n) :
    eval x (geometric D.pure)=dot ((D.frame x).1-(D.frame (D.liftSection x)).1) (segreFourValues (D.frame x).2) := by
  have eq : geometric D.pure=geometric F-linearPullback D.liftSection (geometric F) := by
    change map (algebraMap K (Alg K)) (_-_)=_
    rw [map_sub,linearPullback_baseChange]
    rfl
  rw [eq,map_sub,eval_linearPullback,D.values,D.values,D.normal]
  change _=(_-_) ⬝ᵥ _
  rw [sub_dotProduct]
  simp only [dot,dotProduct]
  ring

theorem pure_model (D : SegreFibreSection F) :
    presents (geometric D.pure) (fun z : Vec (Alg K) 4 × Vec (Alg K) 4 ↦ dot z.1 (segreFourValues z.2)) := by
  let A := (LinearMap.fst (Alg K) _ _).comp D.frame
  let N := (LinearMap.snd (Alg K) _ _).comp D.frame
  refine ⟨(A-A.comp D.liftSection).prod N,?_,D.pure_value⟩
  rintro ⟨a,v⟩
  obtain ⟨w,hw⟩ := D.onto (0,v)
  obtain ⟨u,hu⟩ := D.onto (a+A (D.liftSection w),0)
  have zero := D.kills u (by rw [hu])
  refine ⟨w+u,Prod.ext ?_ ?_⟩
  · change (D.frame (w+u)).1-(D.frame (D.liftSection (w+u))).1=a
    rw [map_add,D.liftSection.map_add,zero,add_zero,hw,hu,Prod.fst_add]
    change 0+(a+A (D.liftSection w))-A (D.liftSection w)=_
    abel
  · change (D.frame (w+u)).2=v
    rw [map_add,hw,hu]; simp

theorem pure_geoForm [CharZero K] (D : SegreFibreSection F) (hom : F.IsHomogeneous 3) : geoForm 3 D.pure := by
  have h : D.pure.IsHomogeneous 3 := hom.sub (homogeneous_linearPullback D.sectionMap hom)
  exact ⟨h,trilinearFour_irreducible (h.map _) D.pure_model⟩

theorem idempotent (D : SegreFibreSection F) (x : Vec K n) : D.sectionMap (D.sectionMap x)=D.sectionMap x := by
  let φ := algebraMap K (Alg K)
  have h := D.sameSection (D.normal (extendVec φ x))
  rw [D.descends,D.descends] at h
  exact funext fun i ↦ φ.injective (congrFun h i)

theorem translate (D : SegreFibreSection F) {x y : Vec K n} (same : D.sectionMap x=D.sectionMap y)
    (hx : eval x F=0) (hy : eval y F=0) : eval (x-y+D.sectionMap x) D.pure=0 := by
  let φ := algebraMap K (Alg K)
  let a := extendVec φ x
  let b := extendVec φ y
  have sections : D.liftSection a=D.liftSection b := (D.descends x).trans ((congrArg (extendVec φ) same).trans (D.descends y).symm)
  have normals : (D.frame a).2=(D.frame b).2 :=
    (D.normal a).symm.trans ((congrArg (fun z ↦ (D.frame z).2) sections).trans (D.normal b))
  let z := a-b+D.liftSection a
  have parm : (D.frame z).2=(D.frame a).2 := by
    simp only [z,map_add,map_sub,Prod.snd_add,Prod.snd_sub,D.normal,normals,sub_self,zero_add]
  have nsec := D.sameSection parm
  have diff : eval a (geometric F)-eval b (geometric F)=0 := by
    change eval (φ ∘ x) (map φ F)-eval (φ ∘ y) (map φ F)=0
    rw [←MvPolynomial.map_eval φ x F,←MvPolynomial.map_eval φ y F,hx,hy,sub_self]
  rw [D.values,D.values,←normals] at diff
  apply φ.injective
  rw [map_zero,MvPolynomial.map_eval]
  have coords : extendVec φ (x-y+D.sectionMap x)=z := by
    rw [show z=a-b+D.liftSection a from rfl,D.descends]
    funext i; simp [extendVec,a,b,φ]
  change eval (extendVec φ (x-y+D.sectionMap x)) (geometric D.pure)=0
  rw [coords,D.pure_value,parm,nsec]
  have free : (D.frame z).1-(D.frame (D.liftSection a)).1=(D.frame a).1-(D.frame b).1 := by
    simp [z]
  rw [free]
  change (_-_) ⬝ᵥ _=0
  rw [sub_dotProduct]
  change _ ⬝ᵥ _+_-(_ ⬝ᵥ _+_)=0 at diff
  linear_combination diff

end SegreFibreSection
end DimensionGrowth
