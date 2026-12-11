/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilBinaryHessianParameter
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilCoordinates
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicTriplePoints
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! Ground-field transverse binary sections of ternary cubics. For a
binary cubic, a geometric multiple root already gives a rational
multiple root. In a plane with a prescribed nonvertical normal, each
rational smooth point determines at most one tangent plane. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

private theorem binaryCubic_smoothExt [NeZero (2:k)] [NeZero (3:k)] (P : Poly k 2)
    (hom : P.IsHomogeneous 3) (reg : singularCone P ⊆ {0}) :
    singularCone (geometric P) ⊆ {0} := by
  classical
  have nz : P ≠ 0 := by
    intro eq
    have v : (![1,0] : Vec k 2) ∈ singularCone P := by simp [eq,singularCone]
    exact one_ne_zero (congrFun (reg v : (![1,0] : Vec k 2) = 0) 0)
  obtain ⟨a,B,C₁,d,_,_,_,_,_,_,top,_⟩ := binaryCubic_coefficients P (hom.totalDegree nz)
  rw [homogeneousComponent_eq_self hom] at top
  let b := B/3
  let c := C₁/3
  have three : (3:k) ≠ 0 := NeZero.ne _
  have hb : 3*b=B := by dsimp [b]; field_simp
  have hc : 3*c=C₁ := by dsimp [c]; field_simp
  have shape : P = WeilDeformation.cubic a b c d := by
    rw [top]; unfold WeilDeformation.cubic; rw [hb,hc]; ring
  have disc : binaryCubicDelta a b c d ≠ 0 := by
    apply binaryCubicDelta_of_smooth (NeZero.ne _)
    intro x y dx dy
    have z : (![x,y] : Vec k 2) ∈ singularCone P := by
      rw [shape]
      constructor
      · simp [WeilDeformation.cubic]
        linear_combination x*dx+y*dy
      · intro i
        fin_cases i <;> simp [WeilDeformation.cubic,pderiv_X]
        · linear_combination 3*dx
        · linear_combination 3*dy
    have zero : (![x,y] : Vec k 2)=0 := reg z
    exact ⟨congrFun zero 0,congrFun zero 1⟩
  let ι := algebraMap k (Alg k)
  have geo : geometric P = WeilDeformation.cubic (ι a) (ι b) (ι c) (ι d) := by
    simp [shape,geometric,WeilDeformation.cubic,ι,map_ofNat]
  rw [geo]
  apply WeilDeformation.cubicSmooth
  · simpa only [binaryCubicDelta,map_sub,map_pow,map_mul,map_ofNat,map_zero] using
      (ι.injective.ne disc : ι (binaryCubicDelta a b c d) ≠ ι 0)
  · simpa only [map_ofNat,map_zero] using (ι.injective.ne three : ι 3 ≠ ι 0)

/-- The binary plane with its two slope coordinates in the ground field. -/
def cubicRatioPlane (s : Vec k 2) : Vec k 2 →ₗ[k] Vec k 3 :=
  (!![1,0;0,1;s 0,s 1] : Matrix (Fin 3) (Fin 2) k).mulVecLin

theorem cubicRatioPlane_apply (s x : Vec k 2) : cubicRatioPlane s x = ![x 0,x 1,s 0*x 0+s 1*x 1] := by
  funext i
  fin_cases i <;> simp [cubicRatioPlane,mulVec,dotProduct,Fin.sum_univ_two]

/-- A cubic with no rational projective singular point admits a rational
plane with geometrically smooth cubic restriction once q exceeds four. -/
theorem cubicRatio_transversePlane [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    (large : 4 < Fintype.card k) (P : Poly k 3) (hom : P.IsHomogeneous 3)
    (regular : singularCone P ⊆ {0}) :
    ∃ s : Vec k 2, let Q := linearPullback (cubicRatioPlane s) P
      Q ≠ 0 ∧ singularCone (geometric Q) ⊆ {0} := by
  classical
  let Q (s : Vec k 2) := linearPullback (cubicRatioPlane s) P
  have enough : ∃ s, singularCone (Q s) ⊆ {0} := by
    by_contra! all
    have bad (s : Vec k 2) : ∃ x : Vec k 2, x ∈ singularCone (Q s) ∧ x≠0 := by
      simpa [Set.not_subset] using all s
    choose x hx nx using bad
    let w (s : Vec k 2) := cubicRatioPlane s (x s)
    have nw (s) : w s ≠ 0 := by
      intro z; apply nx s; funext i
      rw [show w s = _ from cubicRatioPlane_apply s (x s)] at z
      fin_cases i
      · exact congrFun z 0
      · exact congrFun z 1
    let D (z : Vec k 3) (i : Fin 3) := eval z (pderiv i P)
    have on (s) : eval (w s) P = 0 := (eval_linearPullback _ _ _).symm.trans (hx s).1
    have grad (s : Vec k 2) (i : Fin 2) : D (w s) i.castSucc + s i*D (w s) 2=0 := by
      have dir : eval (w s) (polar P (cubicRatioPlane s (Pi.single i 1))) = 0 := by
        rw [show w s = _ from rfl,← eval_linearPullback,← polar_linearPullback]
        simp [polar,smul_eq_C_mul,show ∀ j, eval (x s) (pderiv j (linearPullback (cubicRatioPlane s) P))=0 from (hx s).2]
      rw [cubicRatioPlane_apply] at dir
      fin_cases i <;> simpa [polar,smul_eq_C_mul,D,Fin.sum_univ_three,Pi.single_apply] using dir
    have last (s) : D (w s) 2 ≠ 0 := by
      intro z
      apply nw s
      apply regular
      refine ⟨on s,?_⟩
      intro i
      fin_cases i
      · simpa [z] using grad s 0
      · simpa [z] using grad s 1
      · exact z
    let S := {v : Vec k 3 | eval v P=0}
    let encode (p : Vec k 2 × kˣ) : S := ⟨(p.2:k) • w p.1, by
      change eval _ P = 0; rw [hom.eval_smul,on,mul_zero]⟩
    have recov (s : Vec k 2) (u : kˣ) (i : Fin 2) :
        s i = -D (encode (s,u)).val i.castSucc / D (encode (s,u)).val 2 := by
      have scale (j : Fin 3) : D (encode (s,u)).val j = (u:k)^2 * D (w s) j :=
        (show (pderiv j P).IsHomogeneous 2 from hom.pderiv).eval_smul _ _
      rw [scale,scale,eq_div_iff (mul_ne_zero (pow_ne_zero _ u.ne_zero) (last s))]
      linear_combination (u:k)^2 * grad s i
    have inj : Function.Injective encode := by
      rintro ⟨s,u⟩ ⟨t,v⟩ eq
      have st : s=t := funext fun i ↦ (recov s u i).trans (eq ▸ (recov t v i).symm)
      subst t
      congr 1
      apply Units.ext
      exact smul_left_injective k (nw s) (congrArg Subtype.val eq)
    have nz : P≠0 := by
      intro e
      have h : (![1,0,0] : Vec k 3) ∈ singularCone P := by simp [e,singularCone]
      exact one_ne_zero (congrFun (regular h : (![1,0,0] : Vec k 3) = 0) 0)
    have count := Fintype.card_le_of_injective encode inj
    have upper : Fintype.card S ≤ 3*(Fintype.card k)^2 := by
      rw [←Nat.card_eq_fintype_card]
      change S.ncard ≤ _
      exact (finiteFieldPolynomial_zeroCard P nz).trans (Nat.mul_le_mul_right _ hom.totalDegree_le)
    have h := count.trans upper
    rw [Fintype.card_prod,Fintype.card_units,Fintype.card_fun,Fintype.card_fin] at h
    exact (Nat.not_lt_of_ge h) (by
      rw [Nat.mul_comm 3]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos Fintype.card_pos _))
  obtain ⟨s,reg⟩ := enough
  refine ⟨s,?_,binaryCubic_smoothExt (Q s) (homogeneous_linearPullback _ hom) reg⟩
  intro e
  have h : (![1,0] : Vec k 2) ∈ singularCone (Q s) := by
    change (![1,0] : Vec k 2) ∈ singularCone (linearPullback (cubicRatioPlane s) P)
    simp [e,singularCone]
  exact one_ne_zero (congrFun (reg h : (![1,0] : Vec k 2) = 0) 0)

end DimensionGrowth
