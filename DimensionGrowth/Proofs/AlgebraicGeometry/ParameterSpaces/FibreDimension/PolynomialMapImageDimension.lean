/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeConormalRank
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceTangentTests
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Dimension of the image of a polynomial map on affine space in
characteristic zero. The argument uses coordinate relations on the
image and the independent differentials of a transcendence basis. -/

public noncomputable section
open Module Matrix KaehlerDifferential MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n f : ℕ}

private theorem polynomialImage_rank_le {d : ℕ} (Q : Fin f → Poly k n)
    (dim : dimAtMost (Set.range (fun x i ↦ eval x (Q i))) d) (y : Vec k n) :
    (jacobian Q y).rank≤d := by
  classical
  by_contra! high
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (jacobian Q y) (d+1)).mp high
  let R := Q ∘ a
  let value (x : Vec k n) (i : Fin (d+1)) := eval x (R i)
  have comp (P : Poly k (d+1)) (x : Vec k n) : eval x (aeval R P)=eval (value x) P := by
    change aeval (R:=k) x (aeval R P)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  obtain ⟨P,np,relation⟩ := coordinate_equation_of_dimension _ dim (Nat.lt_succ_self d) a
  obtain ⟨_,select⟩ := finiteTangentTests P np
  have allP : ∀ z∈Set.range value,eval z P=0 := by
    rintro z ⟨x,hx⟩
    rw [←hx]
    exact relation (fun i ↦ eval x (Q i)) (Set.mem_range_self x)
  obtain ⟨⟨A,j⟩,_,van,_,⟨w,rfl⟩,active⟩ := select (Set.range value) ⟨_,Set.mem_range_self 0⟩ allP
  have zero : aeval R A=0 := MvPolynomial.funext (fun x ↦ (comp A x).trans
    ((van _ (Set.mem_range_self x)).trans (map_zero _).symm))
  let S : Matrix (Fin (d+1)) (Fin (d+1)) (Poly k n) := fun i j ↦ pderiv (b j) (R i)
  have mat (x : Vec k n) : S.map (eval x)=(jacobian Q x).submatrix a b := rfl
  have nonzero : S.det≠0 := fun eq ↦ minor (by
    rw [←mat]; exact ((eval y).map_det S).symm.trans (eq ▸ map_zero _))
  have der : aeval R (pderiv j A)≠0 := fun eq ↦ active (by rw [←comp,eq,map_zero])
  obtain ⟨x,both⟩ : ∃ x : Vec k n,eval x (S.det*aeval R (pderiv j A))≠0 := by
    by_contra! all
    exact mul_ne_zero nonzero der (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  rw [map_mul] at both
  let C := S.map (eval x)
  have unit : IsUnit C.transpose := (isUnit_iff_isUnit_det _).mpr ((det_transpose C).symm ▸
    ((eval x).map_det S ▸ (left_ne_zero_of_mul both)).isUnit)
  let v (i : Fin (d+1)) := eval x (aeval R (pderiv i A))
  have kill : C.transpose *ᵥ v=0 := by
    funext l
    have eq := congrArg (eval x) (congrArg (pderiv (b l)) zero)
    rw [map_zero,map_zero,pderiv_aeval,map_sum] at eq
    change (∑ i, eval x (pderiv (b l) (R i))*v i)=0
    simpa only [v,map_mul,mul_comm] using eq
  have vz := Matrix.mulVec_injective_iff_isUnit.mpr unit (kill.trans (C.transpose.mulVec_zero).symm)
  exact right_ne_zero_of_mul both (congrFun vz j)

/-- The Krull dimension of the affine output closure is the largest
Jacobian rank attained at any source point. -/
theorem polynomialImage_dimension_of_jacobian (Q : Fin f → Poly k n) {r : ℕ}
    (cap : ∀ x,(jacobian Q x).rank≤r) (hit : ∃ x,r≤(jacobian Q x).rank) :
    affineDim (Set.range (fun x i ↦ eval x (Q i)))=r := by
  classical
  let S := Set.range (fun x i ↦ eval x (Q i))
  let L := FractionRing (Poly k n)
  let φ := IsScalarTower.toAlgHom k (Poly k n) L
  let g (i : Fin f) := φ (Q i)
  let x (i : Fin n) := φ (X i)
  have ev : aeval x=φ := by ext; simp [x]
  let I := RingHom.ker (aeval (R:=k) g).toRingHom
  let : I.IsPrime := RingHom.ker_isPrime _
  have agreed : vanishingIdeal k S=I := by
    ext P
    have subst : φ.comp (aeval Q)=aeval g := by ext; simp [g]
    change (∀ y∈S,aeval (R:=k) y P=0) ↔ aeval g P=0
    rw [←subst,AlgHom.comp_apply]
    change _ ↔ algebraMap (Poly k n) L (aeval Q P)=0
    rw [map_eq_zero_iff _ (IsFractionRing.injective (Poly k n) L)]
    have val (y : Vec k n) : aeval (R:=k) y (aeval Q P)=aeval (R:=k) (fun i ↦ eval y (Q i)) P := by
      rw [comp_aeval_apply]; rfl
    refine ⟨fun h ↦ MvPolynomial.funext (fun y ↦ (val y).trans ((h _ (Set.mem_range_self y)).trans (map_zero _).symm)),?_⟩
    rintro h _ ⟨y,rfl⟩
    rw [←val,h,map_zero]
  obtain ⟨d,a,dimension,ind⟩ := independent_projective_coordinates I
  have dim : affineDim S=d := by rw [affineDim,agreed,dimension]
  obtain ⟨y,rk⟩ := hit
  have atLeast := rk.trans (polynomialImage_rank_le Q (dimAtMost_of_affineDim_le _ (d:=d) dim.le) y)
  let incl := Ideal.kerLiftAlg (aeval (R:=k) g)
  have algInd : AlgebraicIndependent k (fun i ↦ g (a i)) := by
    have eq : (incl ∘ fun i ↦ Ideal.Quotient.mkₐ k I (X (a i)))=fun i ↦ g (a i) :=
      funext (fun i ↦ aeval_X g (a i))
    exact eq ▸ ind.map' (f:=incl) (Ideal.kerLiftAlg_injective _)
  let M : Matrix (Fin f) (Fin n) (Poly k n) := fun i j ↦ pderiv j (Q i)
  let A := M.map φ.toRingHom
  let T := Fintype.linearCombination L fun j ↦ D k L (x j)
  have rows : LinearIndependent L (fun i ↦ A.row (a i)) := by
    apply LinearIndependent.of_comp T
    have eq : T ∘ (fun i ↦ A.row (a i))=fun i ↦ D k L (g (a i)) := by
      funext i
      change (∑ j,φ (pderiv j (Q (a i))) • D k L (x j))=D k L (φ (Q (a i)))
      rw [←ev,←differential_aeval_coordinates]
    exact eq ▸ independentCoordinate_differentials algInd
  have lower := Submodule.finrank_mono (Submodule.span_mono (R:=L)
    (show Set.range (fun i ↦ A.row (a i))⊆Set.range A.row from fun _ ⟨i,e⟩ ↦ ⟨a i,e⟩))
  rw [finrank_span_eq_card rows,Fintype.card_fin,A.finrank_span_range_row] at lower
  obtain ⟨p,q,minor⟩ := (flagFrame_rank_iff_minor A d).mp lower
  have nminor : (M.submatrix p q).det≠0 := fun eq ↦ minor (by
    rw [show A=M.map φ.toRingHom from rfl,←φ.toRingHom.map_det_submatrix,eq,map_zero])
  obtain ⟨w,nonzero⟩ : ∃ w : Vec k n,eval w (M.submatrix p q).det≠0 := by
    by_contra! all
    exact nminor (MvPolynomial.funext (fun w ↦ (all w).trans (map_zero _).symm))
  have dw := (flagFrame_rank_iff_minor (jacobian Q w) d).mpr ⟨p,q,(eval w).map_det_submatrix M p q ▸ nonzero⟩
  exact dim.trans (congrArg (fun i : ℕ ↦ (i : WithBot ℕ∞)) ((dw.trans (cap w)).antisymm atLeast))

end DimensionGrowth
