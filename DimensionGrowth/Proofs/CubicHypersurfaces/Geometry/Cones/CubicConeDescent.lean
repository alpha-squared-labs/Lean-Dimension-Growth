/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannFrames
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.RingTheory.Polynomial.Basic

/-! Descending a uniform projective estimate along a cone with one free
coordinate. The lifts use relative widths at every infinite place of K. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

theorem geoForm_freeCoordinate {k : Type} [Field k] {n d : ℕ} {F : Poly k n}
    (geo : geoForm d F) : geoForm d (rename Fin.succ F) := by
  refine ⟨geo.1.rename_isHomogeneous, ?_⟩
  rw [geometric, map_rename]
  let e := finSuccEquiv (Alg k) n
  apply (MulEquiv.irreducible_iff e.toMulEquiv).mp
  have constant (g : Poly (Alg k) n) : e (rename Fin.succ g) = Polynomial.C g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [e, finSuccEquiv_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [map_mul, hp, e, finSuccEquiv_X_succ]
  change Irreducible (e (rename Fin.succ (geometric F)))
  rw [constant]
  exact (Polynomial.prime_C_iff.mpr geo.2.prime).irreducible

/-- Each point of height at most B has at least B distinct lifts on the
cone, all of height at most a field-dependent multiple of B. -/
theorem cubicEstimate_descend_freeCoordinate (boxes : Claim.boxesAndGrid)
    (K : Type) [Field K] [NumberField K] (n : ℕ) (ε : ℝ)
    (cone : cubicEstimate K (n+1) (fun _ _ ↦ True) ε) :
    cubicEstimate K n (fun _ _ ↦ True) ε := by
  classical
  obtain ⟨c,hc,count⟩ := cone
  obtain ⟨a,balanced⟩ := boxes.1 K n
  obtain ⟨q,hq,scalars⟩ := integralScalars_lower K
  let D := max q a
  have hD : 1 ≤ D := hq.trans (le_max_left ..)
  have dp := zero_lt_one.trans_le hD
  let u := (n:ℝ)-2+ε
  refine ⟨c*D^(u+1),mul_pos hc (Real.rpow_pos_of_pos dp _),?_⟩
  intro F geo B hB _
  have hb : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le hb
  let G : Poly K (n+1) := rename Fin.succ F
  have geoG := geoForm_freeCoordinate geo
  have bound := count G geoG (D*B) (hB.trans (le_mul_of_one_le_left bp.le hD)) trivial
  obtain ⟨T,enough,width⟩ := scalars B hb
  choose s ns box using fun p : Point K n ↦
    (balanced p.mulHeight p.one_le_mulHeight).2 p le_rfl
  let x (p : Point K n) := s p • p.rep
  have nz (p) : x p ≠ 0 := smul_ne_zero (ns p) p.rep_ne_zero
  have recovers (p) : Projectivization.mk K (x p) (nz p) = p :=
    ((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨s p,rfl⟩).trans p.mk_rep
  let y (v : Point K n × K) : Vec K (n+1) := Fin.cons v.2 (x v.1)
  have ny (v) : y v ≠ 0 := fun h ↦ nz v.1 (funext fun i ↦ congrFun h i.succ)
  let lift (v) := Projectivization.mk K (y v) (ny v)
  have injective : Function.Injective lift := by
    rintro ⟨p,t⟩ ⟨p',t'⟩ eq
    obtain ⟨s₀,scale⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp eq
    have tail : s₀ • x p' = x p := funext fun i ↦ congrFun scale i.succ
    have same : p = p' := (recovers p).symm.trans
      (((Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨s₀,tail⟩).trans (recovers p'))
    subst p'
    have one : s₀ = 1 := smul_left_injective K (nz p) (tail.trans (one_smul K _).symm)
    rw [one,one_smul] at scale
    exact Prod.ext rfl (congrFun scale 0).symm
  let S := atHeight (hypersurface F) B
  have into : Set.MapsTo lift (S ×ˢ (T : Set K)) (atHeight (hypersurface G) (D*B)) := by
    rintro ⟨p,t⟩ ⟨hp,ht⟩
    have val : eval (y (p,t)) G = 0 := by
      rw [show eval (y (p,t)) G = eval (x p) F from eval_rename _ _ _]
      change eval (s p • p.rep) F = 0
      rw [geo.1.eval_smul,show eval p.rep F = 0 from hp.1,mul_zero]
    obtain ⟨z,rep⟩ := Projectivization.exists_smul_eq_mk_rep K (y (p,t)) (ny _)
    refine ⟨?_,?_⟩
    · change eval (lift (p,t)).rep G = 0
      rw [← rep,Units.smul_def,geoG.1.eval_smul,val,mul_zero]
    · change (Projectivization.mk K (y (p,t)) (ny _)).mulHeight ≤ D*B
      rw [Projectivization.mulHeight_mk]
      apply height_of_integralWidth _ (one_le_mul_of_one_le_of_one_le hD hb)
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨(width t ht).1, fun v ↦ ((width t ht).2 v).trans
          (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩
      · exact ⟨(box p).1 j,fun v ↦ ((box p).2 j v).trans
          (mul_le_mul (le_max_right ..) hp.2 p.mulHeight_pos.le dp.le)⟩
  refine ⟨atHeight_finite _ _,?_⟩
  have size := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard_of_injOn lift into injective.injOn bound.1)
  rw [Set.ncard_prod,Nat.cast_mul,Set.ncard_coe_finset] at size
  apply (mul_le_mul_iff_left₀ bp).mp
  calc
    (S.ncard:ℝ)*B ≤ S.ncard*T.card := mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg _)
    _ ≤ _ := size.trans bound.2
    _ = (c*D^(u+1)*B^u)*B := by
      rw [show ((n+1:ℕ):ℝ)-2+ε = u+1 by push_cast; dsimp [u]; ring,
        Real.mul_rpow dp.le bp.le,Real.rpow_add_one bp.ne']
      ring

end DimensionGrowth
