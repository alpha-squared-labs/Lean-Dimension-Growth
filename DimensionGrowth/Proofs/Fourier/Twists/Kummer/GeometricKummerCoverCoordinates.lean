/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPhaseCoordinates
public import DimensionGrowth.Proofs.Fourier.Twists.Kummer.KummerOriginalAffineChart

/-! On the reduced closure of an arbitrary original constructible fibre,
the coordinate ring obtained by adjoining a square root is the coordinate
ring of the closure of the actual double cover in its original coordinates. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth
open FourierConstructibleCurve
namespace KummerSign

theorem cover_linearForm {A : Type} [CommRing A] (u : A) (s : Cover u) :
    ∃ a b : A, s = AdjoinRoot.of (equation u) a + AdjoinRoot.of (equation u) b * AdjoinRoot.root (equation u) := by
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective s
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,b,ha⟩ := hp
    obtain ⟨c,d,hc⟩ := hq
    exact ⟨a+c,b+d,by rw [map_add,ha,hc,map_add,map_add]; ring⟩
  | monomial n a =>
    induction n with
    | zero => exact ⟨a,0,by simp [Polynomial.monomial_zero_left]⟩
    | succ n ih =>
      obtain ⟨b,c,hc⟩ := ih
      refine ⟨c*u,b,?_⟩
      rw [← Polynomial.monomial_mul_X,map_mul,hc,AdjoinRoot.mk_X,map_mul]
      rw [show AdjoinRoot.of (equation u) u = AdjoinRoot.root (equation u)^2 from (root_square u).symm]
      ring

end KummerSign
namespace Twists
open KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {p n m : ℕ} (T : Twists k p n m) (z : Vec (Alg k) p)
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "Y₀" => T.kummerCover.domain z
local notation "I" => vanishingIdeal (Alg k) S
local notation "J" => vanishingIdeal (Alg k) Y₀
local notation "A" => fourierComponentRing S
local notation "B" => fourierComponentRing Y₀
local notation "u" => Ideal.Quotient.mk I (T.kummerUnitPolynomial z)

def kummerClosurePull : (A) →ₐ[Ω] (B) :=
  Ideal.Quotient.liftₐ (I) ((Ideal.Quotient.mkₐ _ _).comp (rename Fin.castSucc)) fun F hF ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro y hy
    change eval y (rename Fin.castSucc F) = 0
    rw [eval_rename]
    exact hF _ hy.1

theorem kummerClosurePull_mk (F : Poly Ω n) : T.kummerClosurePull z (Ideal.Quotient.mk (I) F) =
    Ideal.Quotient.mk (J) (rename Fin.castSucc F) := rfl

def kummerClosureRoot : B := Ideal.Quotient.mk (J) (X (Fin.last n))

theorem kummerClosureRoot_square : T.kummerClosureRoot z ^ 2 = T.kummerClosurePull z (u) := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk (J) (X (Fin.last n)) ^ 2 - Ideal.Quotient.mk (J) (rename Fin.castSucc (T.kummerUnitPolynomial z)) = 0
  rw [← map_pow,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro y hy
  change eval y _ = 0
  rw [map_sub,map_pow,eval_X,eval_rename,sub_eq_zero]
  exact hy.2.trans (T.kummerUnitPolynomial_eval z (Fin.init y)).symm

def kummerClosureMap : Cover (u) →+* (B) :=
  AdjoinRoot.lift (T.kummerClosurePull z).toRingHom (T.kummerClosureRoot z)
    (by simp only [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
          Polynomial.eval₂_C,sub_eq_zero]; exact T.kummerClosureRoot_square z)

theorem kummerClosureMap_base (a : A) :
    T.kummerClosureMap z (AdjoinRoot.of (equation (u)) a) = T.kummerClosurePull z a :=
  AdjoinRoot.lift_of _

theorem kummerClosureMap_root :
    T.kummerClosureMap z (AdjoinRoot.root (equation (u))) = T.kummerClosureRoot z :=
  AdjoinRoot.lift_root _

theorem kummerClosureMap_surjective : Function.Surjective (T.kummerClosureMap z) := by
  intro c
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective c
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨AdjoinRoot.of (equation (u)) (algebraMap Ω (A) a),
      (T.kummerClosureMap_base z _).trans ((T.kummerClosurePull z).commutes a)⟩
  | add F G ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X F j ih =>
    obtain ⟨a,ha⟩ := ih
    suffices h : ∃ s, T.kummerClosureMap z s = Ideal.Quotient.mk (J) (X j) by
      obtain ⟨s,hs⟩ := h
      exact ⟨a*s,by rw [map_mul,ha,hs,map_mul]⟩
    cases j using Fin.lastCases with
    | last => exact ⟨_,T.kummerClosureMap_root z⟩
    | cast i =>
      refine ⟨AdjoinRoot.of (equation (u)) (Ideal.Quotient.mk (I) (X i)),?_⟩
      rw [T.kummerClosureMap_base]
      change Ideal.Quotient.mk (J) (rename Fin.castSucc (X i)) = _
      rw [rename_X]

theorem kummerClosureMap_injective {b : ℕ} (size : T.size b) (odd : ringChar k ≠ 2) :
    Function.Injective (T.kummerClosureMap z) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  intro s hs
  change T.kummerClosureMap z s = 0 at hs
  obtain ⟨a,c,form⟩ := cover_linearForm (u) s
  obtain ⟨F,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨G,rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [form,map_add,map_mul,T.kummerClosureMap_base,T.kummerClosureMap_base,T.kummerClosureMap_root] at hs
  let H : Poly Ω (n+1) := rename Fin.castSucc F + rename Fin.castSucc G * X (Fin.last n)
  have mem : H ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [H,map_add,map_mul,T.kummerClosurePull_mk,kummerClosureRoot] using hs
  have value (x : Vec Ω n) (hx : x ∈ S) (r : Ω) (hr : r^2 = eval x (T.kummerUnitPolynomial z)) :
      eval x F + eval x G * r = 0 := by
    let y := Fin.snoc (α := fun _ : Fin (n+1) ↦ Ω) x r
    have proj : Fin.init y = x := Fin.init_snoc ..
    have last : y (Fin.last n) = r := Fin.snoc_last ..
    have inside : y ∈ Y₀ := by
      change Fin.init y ∈ S ∧ y (Fin.last n)^2 = _
      rw [proj,last]
      exact ⟨hx,hr.trans (T.kummerUnitPolynomial_eval z x)⟩
    have h := mem y inside
    change eval y H = 0 at h
    simpa only [H,map_add,map_mul,eval_X,eval_rename,show y ∘ Fin.castSucc = x from proj,last] using h
  have both (x : Vec Ω n) (hx : x ∈ S) : eval x F = 0 ∧ eval x G = 0 := by
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (eval x (T.kummerUnitPolynomial z)) (by decide : 0 < 2)
    have nz : r ≠ 0 := by rintro rfl; exact T.kummerUnitPolynomial_nonzero z size x hx (by simpa using hr.symm)
    have pos := value x hx r hr
    have neg := value x hx (-r) (by simpa only [neg_sq] using hr)
    have two : (2 : Ω) ≠ 0 := by simpa only [map_ofNat] using (map_ne_zero (algebraMap k Ω)).mpr (Ring.two_ne_zero odd)
    have prod : (2:Ω) * (eval x G * r) = 0 := by linear_combination pos - neg
    have g := (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left two)).resolve_right nz
    exact ⟨by simpa only [g,zero_mul,add_zero] using pos,g⟩
  have f : Ideal.Quotient.mk (I) F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr fun x hx ↦ (both x hx).1
  have g : Ideal.Quotient.mk (I) G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr fun x hx ↦ (both x hx).2
  change s = 0
  simp [form,f,g]

/-- The intrinsic two-sheeted algebra and the reduced closure of the
original frequency cover agree before restricting to the unit chart. -/
def kummerClosureEquiv {b : ℕ} (size : T.size b) (odd : ringChar k ≠ 2) :
    Cover (u) ≃ₐ[Ω] (B) :=
  AlgEquiv.ofBijective (AdjoinRoot.liftAlgHom (equation (u)) (T.kummerClosurePull z)
    (T.kummerClosureRoot z) (by simp only [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,sub_eq_zero]; exact T.kummerClosureRoot_square z))
    ⟨T.kummerClosureMap_injective z size odd,T.kummerClosureMap_surjective z⟩

end Twists
end DimensionGrowth
