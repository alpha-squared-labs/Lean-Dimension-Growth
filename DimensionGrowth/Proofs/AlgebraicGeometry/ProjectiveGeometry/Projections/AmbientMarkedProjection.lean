/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientOuterProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionFibres
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.Algebra.MvPolynomial.Funext

/-! Marked linear sections of the actual inner projection. The
separable residual roots are lifted through a finite outer projection.
The inner inverse chart prevents two of their lifts from determining
the same point, and also controls the rest of the affine fibre. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

/-- Taking the image of a set under an arbitrary linear map cannot increase
the dimension of its affine closure. -/
theorem linearImage_affineDim_le (L : Vec k n →ₗ[k] Vec k d) (S : Set (Vec k n)) :
    affineDim (L '' S) ≤ affineDim S := by
  let f (i : Fin d) : Poly k (n+0) := functionalPolynomial ((LinearMap.proj i).comp L)
  have sub : L '' S ⊆ parametrizedImage (a:=0) S f := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨x,hx,0,?_⟩
    rw [show Fin.append x (0 : Vec k 0)=x from funext (fun i ↦ Fin.append_left x 0 i)]
    exact funext fun i ↦ eval_functionalPolynomial _ _
  exact (affineDim_mono sub).trans (by simpa only [Nat.cast_zero,add_zero] using parametrizedImage_dimension S f)

/-- If the centre maps to the first axis, the tails of the outer
projection factor through the actual inner projection. -/
theorem SpanningCubicProjection.outerTail {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}
    (P : SpanningCubicProjection F S p) (A : Vec k (n+1) →ₗ[k] Vec k (d+1))
    (center : A p = Pi.single 0 1) (onto : Function.Surjective A) :
    ∃ R : Vec k n →ₗ[k] Vec k d, Function.Surjective R ∧
      ∀ x : Vec k (n+1), R (P.directionMap x) = Fin.tail (A x) := by
  let L : Vec k n →ₗ[k] Vec k (n+1) := LinearMap.pi (Fin.cons 0 (fun i ↦ LinearMap.proj i))
  let K : Vec k (d+1) →ₗ[k] Vec k d := LinearMap.pi (fun i ↦ LinearMap.proj i.succ)
  let B := K.comp (A.comp P.frame.toLinearMap)
  let R := B.comp L
  have radial : B (Pi.single 0 1) = 0 := by
    change K (A (P.frame (Pi.single 0 1))) = 0
    rw [P.centre,center]
    funext i
    simp [K,Fin.succ_ne_zero]
  have fac (x : Vec k (n+1)) : R (P.directionMap x) = Fin.tail (A x) := by
    let z := P.frame.symm x
    have split : z = z 0 • (Pi.single 0 (1:k)) + L (Fin.tail z) := by
      funext i
      cases i using Fin.cases <;> simp [L,Fin.tail,Fin.succ_ne_zero]
    have eq := congrArg B split
    rw [map_add,map_smul,radial,smul_zero,zero_add] at eq
    change B (L (Fin.tail z)) = _
    rw [←eq]
    change Fin.tail (A (P.frame (P.frame.symm x))) = _
    rw [P.frame.apply_symm_apply]
  refine ⟨R,fun y ↦ ?_,fac⟩
  obtain ⟨x,hx⟩ := onto (Fin.cons 0 y)
  exact ⟨P.directionMap x,by rw [fac,hx,Fin.tail_cons]⟩

namespace SpanningCubicProjection

variable [IsAlgClosed k] [CharZero k] {F : Poly k (n+1)} {S : Set (Vec k (n+1))} {p : Vec k (n+1)}

set_option maxHeartbeats 650000 in
/-- One nonzero normalized fibre in the projected coordinates contains
exactly as many marked points as residual roots of the hypersurface
pencil. There may be other points of the fibre. The whole fibre is
finite; every mark also avoids the prescribed small set. -/
theorem markedPencilFibre (P : SpanningCubicProjection F S p) (wide : 4 ≤ n) (codim : d+4=n)
    (A : Vec k (n+1) →ₗ[k] Vec k (d+2)) (center : A p=Pi.single 0 1) (onto : Function.Surjective A)
    {H : Poly k (d+2)} (irr : Irreducible H) (pos : 0 < H.degreeOf 0)
    (cover : A '' S = {z | eval z H=0}) (finite : ∀ u, {x ∈ S | A x=u}.Finite)
    (E : Set (Vec k n)) (small : dimAtMost E d) :
    ∃ (R : Vec k n →ₗ[k] Vec k (d+1)) (y : Vec k (d+1)) (M : Finset (Vec k n)),
      Function.Surjective R ∧ y ≠ 0 ∧ M.card=H.degreeOf 0 ∧
      {v ∈ P.imageClosure | R v=y}.Finite ∧ ∀ v ∈ M,
        v ∈ P.imageClosure ∧ R v=y ∧ v ∉ E ∧ v ∈ singularCI ![P.quadric,P.residual] := by
  classical
  obtain ⟨R,surj,fac⟩ := P.outerTail A center onto
  obtain ⟨j,bd⟩ := P.inverseBoundary wide
  let B := {x ∈ P.imageClosure | eval x (pderiv j P.quadric)=0}
  have bdim : dimAtMost (B ∪ E) d := dimAtMost_union (by simpa only [show n-4=d by omega] using bd) small
  have dimImage := (linearImage_affineDim_le R (B ∪ E)).trans (affineDim_le_of_dimAtMost bdim)
  obtain ⟨g,ng,van⟩ := coordinate_equation_of_dimension _ (dimAtMost_of_affineDim_le _ dimImage)
    (Nat.lt_succ_self d) id
  obtain ⟨D,nD,test⟩ := projectionPencil_distinctRoots irr pos
  obtain ⟨y,openSet⟩ : ∃ y : Vec k (d+1), eval y (D*g*X 0) ≠ 0 := by
    by_contra! all
    exact (mul_ne_zero (mul_ne_zero nD ng) (X_ne_zero 0))
      (MvPolynomial.funext fun v ↦ (all v).trans (map_zero _).symm)
  rw [map_mul,map_mul,eval_X] at openSet
  have ny : y≠0 := fun z ↦ right_ne_zero_of_mul openSet (congrFun z 0)
  have ngy := right_ne_zero_of_mul (left_ne_zero_of_mul openSet)
  obtain ⟨T,num,roots⟩ := test y (left_ne_zero_of_mul (left_ne_zero_of_mul openSet))
  have avoid (v : Vec k n) (yv : R v=y) : v ∉ B ∪ E := fun hv ↦
    ngy (by simpa using van y ⟨v,hv,yv⟩)
  have chart {v : Vec k n} (vz : v ∈ P.imageClosure) (yv : R v=y) :
      gradientAt P.quadric v j ≠ 0 := fun eq ↦ avoid v yv (Or.inl ⟨vz,eq⟩)
  have imageOn {x : Vec k (n+1)} (hx : x ∈ S) : P.directionMap x ∈ P.imageClosure :=
    zeroLocus_vanishingIdeal_le _ ⟨P.frame.symm x,by simpa using hx,rfl⟩
  have recover {x : Vec k (n+1)} (hx : x ∈ S) (v : Vec k n) (vx : P.directionMap x=v)
      (yv : R v=y) : P.frame.symm x = Fin.cons (-gradientAt P.residual v j / gradientAt P.quadric v j) v := by
    let z := P.frame.symm x
    have tail : Fin.tail z=v := vx
    have sing := P.component.2.2.1 (show z ∈ P.frame ⁻¹' S by simpa [z] using hx)
    have val := (innerProjection_inverseChart P.quadric P.residual v j (chart (vx ▸ imageOn hx) yv) (z 0)).mp
      (show Fin.cons (z 0) v ∈ singularCone (innerProjectionForm P.quadric P.residual) by
        rw [←tail,Fin.cons_self_tail]
        exact sing)
    exact (Fin.cons_self_tail z).symm.trans (by rw [tail,val.2])
  have lift (a : T) : ∃ x ∈ S, A x=Fin.cons a.val y := by
    change Fin.cons a.val y ∈ A '' S
    rw [cover]
    exact (roots _).mp a.property
  choose x hx ax using lift
  let mark (a : T) := P.directionMap (x a)
  have ym (a : T) : R (mark a)=y := by
    change R (P.directionMap (x a))=y
    rw [fac,ax,Fin.tail_cons]
  have inj : Function.Injective mark := by
    intro a b eq
    have u := recover (hx a) _ rfl (ym a)
    have v := recover (hx b) _ rfl (ym b)
    change P.directionMap (x a)=P.directionMap (x b) at eq
    rw [eq] at u
    have ab := (ax a).symm.trans ((congrArg A (P.frame.symm.injective (u.trans v.symm))).trans (ax b))
    exact Subtype.ext (congrFun ab 0)
  let part (a : k) := {x ∈ S | A x = Fin.cons a y}
  have ft : (⋃ a ∈ (T : Set k),part a).Finite := T.finite_toSet.biUnion (fun a _ ↦ finite _)
  have finiteFibre : {v ∈ P.imageClosure | R v=y}.Finite := by
    apply (ft.image P.directionMap).subset
    rintro v ⟨vz,yv⟩
    let z : Vec k (n+1) := Fin.cons (-gradientAt P.residual v j / gradientAt P.quadric v j) v
    let w := P.frame z
    have hw : w∈S := innerProjection_closureInverse P.component.1 P.component.2.2.1 vz j (chart vz yv)
    have dir : P.directionMap w=v := by
      change Fin.tail (P.frame.symm (P.frame z))=v
      rw [P.frame.symm_apply_apply,Fin.tail_cons]
    have tail : Fin.tail (A w)=y := (fac w).symm.trans (by rw [dir]; exact yv)
    have coord : A w = Fin.cons ((A w) 0) y := by rw [←tail,Fin.cons_self_tail]
    have hit : A w ∈ {z | eval z H=0} := cover ▸ Set.mem_image_of_mem A hw
    refine ⟨w,Set.mem_iUnion₂.mpr ⟨(A w) 0,(roots _).mpr ?_,hw,coord⟩,dir⟩
    rw [←coord]
    exact hit
  refine ⟨R,y,Finset.univ.map ⟨mark,inj⟩,surj,ny,by simpa using num,finiteFibre,?_⟩
  intro v hv
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
  refine ⟨imageOn (hx a),ym a,fun he ↦ avoid _ (ym a) (.inr he),?_⟩
  exact innerProjection_singularImage P.quadric P.residual
    ⟨P.frame.symm (x a),P.component.2.2.1 (by simpa using hx a),rfl⟩

end SpanningCubicProjection
end DimensionGrowth
