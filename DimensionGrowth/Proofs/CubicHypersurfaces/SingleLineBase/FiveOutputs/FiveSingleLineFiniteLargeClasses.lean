/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineFiniteHessianCut
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.FourNormalPolarClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts

/-! A small invariant difference space counts the whole cubic. Otherwise
its determinant bounds the size of its original class. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem singularFourSpace_box_of_invariantSections (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (D ε : ℝ) (unit : 1 ≤ D) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K S+4 = n → (S:Set _) ⊆ singularCone F → planeHeight S ≤ D*B →
      (∃ x : Vec (Alg K) n, eval x (geometric F) = 0 ∧ 8 ≤ (hessian (geometric F) x).rank) →
      (∀ p ∈ zeroBox F B, 8 ≤ (hessian F p).rank → let P := quotientFibreSpan S (zeroBox F B) p
        n-6 ≤ finrank K P → (∀ h ∈ P,(hessian F h).rank ≤ 2) → ∃ H, invariantSection F H P) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  classical
  obtain ⟨c,cp,classes⟩ := smallRadical_quotientClasses K n 4
  obtain ⟨d,dp,packing⟩ := differenceClass_packing K n
  obtain ⟨a,ap,cut⟩ := onCubicRankEight_lowHessianBox K n
  obtain ⟨s,sp,sectionCount⟩ := linearSection_pair_zeroBox K n (by omega) 1 ε le_rfl ep
  obtain ⟨g,gp,regular⟩ := regularPolarClass_count K n ε ep
  have dp' : 0 < D := zero_lt_one.trans_le unit
  let C := s+(g+a+c*D*d)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro F S B geo normal two coeff free dim singular height witness geometry
  let X := zeroBox F B
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  by_cases small : ∃ H P : Submodule K (Vec K n), P ≤ S ∧ invariantSection F H P ∧
      n-6 ≤ finrank K P ∧ planeHeight P ≤ B^((finrank K P:ℝ)/2)
  · obtain ⟨H,P,sub,inv,rank,price⟩ := small
    have bound := sectionCount F H P B geo normal two coeff free inv (by omega) (by simpa using price)
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 singular x u v (sub hu) (sub hv))
    exact bound.weaken (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg bp.le _))
  let Y := {p ∈ X | 8 ≤ (hessian F p).rank ∧ p ∉ regularPolarClassPoints F S X}
  let fibre (q : S.mkQ '' Y) := {x ∈ Y | S.mkQ x=q.val}
  have box : X ⊆ integralBox K n B := fun _ h ↦ h.1
  have indices := (classes S B dim one).subset (Set.image_mono (show Y ⊆ integralBox K n B from
    fun _ h ↦ box h.1))
  have each (q : S.mkQ '' Y) : CardBound (fibre q) (d*B^(n-7)) := by
    obtain ⟨p,hp,pq⟩ := q.property
    let P := quotientFibreSpan S X p
    have pack := (packing S X B one box p hp.1).subset
      (S:=fibre q) (fun _ hx ↦ ⟨hx.1.1,hx.2.trans pq.symm⟩)
    apply pack.weaken
    change d*B^(finrank K P)/planeHeight P ≤ d*B^(n-7)
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ dp.le
    by_cases few : finrank K P ≤ n-7
    · exact (div_le_self (pow_nonneg bp.le _) (Height.one_le_mulHeight _)).trans (pow_le_pow_right₀ one few)
    have sub : P ≤ S := Submodule.span_le.mpr (by
      rintro _ ⟨x,⟨_,cls⟩,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero S).mp ((map_sub S.mkQ x p).trans (sub_eq_zero.mpr cls)))
    have low (h) (hh : h∈P) : (hessian F h).rank ≤ 2 := by
      by_contra! high
      exact hp.2.2 ⟨hp.1,h,hh,high⟩
    have rank : n-6 ≤ finrank K P := by omega
    obtain ⟨H,inv⟩ := geometry p hp.1 hp.2.1 rank low
    have price : B^((finrank K P:ℝ)/2) ≤ planeHeight P :=
      le_of_lt (lt_of_not_ge fun low ↦ small ⟨H,P,sub,inv,rank,low⟩)
    apply (div_le_iff₀ (show 0 < planeHeight P from Height.mulHeight_pos _)).mpr
    rw [←Real.rpow_natCast,←Real.rpow_natCast]
    apply (Real.rpow_le_rpow_of_exponent_le one (z:=(↑(n-7):ℝ)+(finrank K P:ℝ)/2) ?_).trans
    · rw [Real.rpow_add bp]
      exact mul_le_mul_of_nonneg_left price (Real.rpow_nonneg bp.le _)
    have cap : (finrank K P : ℝ) + 4 ≤ n := by
      exact_mod_cast (Nat.add_le_add_right (Submodule.finrank_mono sub) 4).trans_eq dim
    rw [Nat.cast_sub (by omega : 7 ≤ n)]
    have n10 : (10:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have high := cardBound_of_set_cover indices Y fibre (fun x hx ↦ ⟨⟨_,x,hx,rfl⟩,hx,rfl⟩) (by positivity) each
  have reg := regular F S B X geo.1 singular two (fun _ h ↦ h)
  have total := ((reg.union (cut F B geo witness two)).union high).subset (S:=X) (fun x hx ↦ by
    by_cases r : x ∈ regularPolarClassPoints F S X
    · exact Or.inl (Or.inl r)
    by_cases rk : 8 ≤ (hessian F x).rank
    · exact Or.inr ⟨hx,rk,r⟩
    · exact Or.inl (Or.inr ⟨hx,by omega⟩))
  apply total.weaken
  have cost : c*(D*B)*B^4*(d*B^(n-7)) = c*D*d*B^((n:ℝ)-2) := by
    rw [show (n:ℝ)-2 = ((5+(n-7):ℕ):ℝ) by rw [Nat.cast_add,Nat.cast_sub (by omega : 7≤n)];push_cast;ring,
      Real.rpow_natCast,pow_add]
    ring
  have up := Real.rpow_le_rpow_of_exponent_le one (le_add_of_nonneg_right (a:=(n:ℝ)-2) ep.le)
  calc _ ≤ g*B^((n:ℝ)-2+ε) + a*B^((n:ℝ)-2) + c*(D*B)*B^4*(d*B^(n-7)) := by gcongr
       _ ≤ (g+a+c*D*d)*B^((n:ℝ)-2+ε) := by rw [cost,add_mul,add_mul]; gcongr
       _ ≤ C*B^((n:ℝ)-2+ε) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left sp.le) (Real.rpow_nonneg bp.le _)

theorem fiveSingleLineFinite_smallSpaceBox (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 10 ≤ n) (D ε : ℝ) (unit : 1 ≤ D) (ep : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (S : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F B →
      finrank K S+4 = n → (S:Set _) ⊆ singularCone F → planeHeight S ≤ D*B →
      (∃ x : Vec (Alg K) n, eval x (geometric F) = 0 ∧ 8 ≤ (hessian (geometric F) x).rank) →
      (∀ p ∈ zeroBox F B, 8 ≤ (hessian F p).rank → let P := quotientFibreSpan S (zeroBox F B) p
        n-6 ≤ finrank K P → (∀ h ∈ P,(hessian F h).rank ≤ 2) → finrank K P ≤ n-6 ∧ ∃ H, invariantSection F H P) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨C,pos,count⟩ := singularFourSpace_box_of_invariantSections K n hn D ε unit ep
  exact ⟨C,pos,fun F S B geo normal two coeff free dim sing ht hit geom ↦
    count F S B geo normal two coeff free dim sing ht hit (fun p hp high big low ↦ (geom p hp high big low).2)⟩

end DimensionGrowth
