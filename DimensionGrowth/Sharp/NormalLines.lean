/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.DivisorDescent
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

def broad (U : Ultrafilter ι) (A : ι → Submodule k (Vec k n)) :=
  ∀ T : Submodule k (Vec k n), T ≠ ⊤ → ∀ᶠ i in U, ¬ A i ≤ T

theorem broadMap {q : Vec k n →ₗ[k] Vec k m} (sur : Function.Surjective q) (rich : broad U A) :
    broad U (fun i ↦ (A i).map q) := by
  intro T ne
  have gap : T.comap q ≠ ⊤ := by
    intro eq
    apply ne
    apply top_unique
    intro x _
    obtain ⟨y,rfl⟩ := sur x
    exact (show y ∈ T.comap q by rw [eq]; exact Submodule.mem_top)
  filter_upwards [rich _ gap] with i hi
  exact fun sub ↦ hi (Submodule.map_le_iff_le_comap.mp sub)

theorem noRays [Infinite k] (hn : 2 ≤ n) (rich : broad U A)
    (small : ∀ᶠ i in U, finrank k (A i) ≤ 1) (b : ℕ) (G : Poly k n)
    (deg : G.totalDegree ≤ b) (nz : G ≠ 0) (many : ∀ᶠ i in U, contained G (A i)) : False := by
  induction b generalizing G with
  | zero =>
    obtain ⟨i,hit⟩ := many.exists
    have z := hit 0 (fun _ _ ↦ dotProduct_zero _)
    apply nz
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg)
    rw [eq,eval_C] at z
    exact eq.trans (by rw [z,map_zero])
  | succ b ih =>
    obtain ⟨i,hit,le,pos⟩ := (many.and (small.and (rich ⊥ (properRank (by rw [finrank_bot];omega))))).exists
    obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show A i ≠ ⊥ from fun e ↦ pos e.le)
    have span := rankOneSpan ha ne le
    obtain ⟨Q,eq⟩ := linForm_dvd_of_vanish a ne G (by
      intro x ax
      apply hit
      intro v hv
      rw [←span] at hv
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [smul_dotProduct,ax,smul_zero])
    have nq := right_ne_zero_of_mul (eq ▸ nz : linForm a * Q ≠ 0)
    rw [eq,totalDegree_mul_of_isDomain (linNz ne) nq,linDeg ne] at deg
    apply ih Q (by omega) nq
    filter_upwards [small,many,rich (A i) (properRank (by omega))] with j dim van out
    have miss : a ∉ A j := fun mem ↦ out (by rw [←span,rankOneSpan mem ne dim])
    apply cancelLinear miss
    intro x hx
    rw [←evLin,←map_mul,←eq]
    exact van x hx

theorem unitDegree {G : Poly k n} (unit : IsUnit G) : G.totalDegree = 0 := by
  obtain ⟨u,rfl⟩ := unit
  have e := totalDegree_mul_of_isDomain (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv,totalDegree_one] at e
  omega

theorem noHyperplane [Infinite k] {F : Poly k n} (irr : Irreducible F) (deg : 2 ≤ F.totalDegree)
    {a : Vec k n} (ne : a ≠ 0) : ∃ x : Vec k n, a ⬝ᵥ x = 0 ∧ eval x F ≠ 0 := by
  by_contra! van
  obtain ⟨G,eq⟩ := linForm_dvd_of_vanish a ne F van
  have nz := right_ne_zero_of_mul (eq ▸ irr.ne_zero : linForm a * G ≠ 0)
  rw [eq,totalDegree_mul_of_isDomain (linNz ne) nz,linDeg ne] at deg
  rcases irr.isUnit_or_isUnit eq with left|right
  · exact (by have := unitDegree left; rw [linDeg ne] at this;omega)
  · have := unitDegree right
    omega

theorem noCommon [Infinite k] {F : Poly k (n+1)} (irr : Irreducible F) (deg : 2 ≤ F.totalDegree)
    (hn : 2 ≤ n) {B : ι → Submodule k (Vec k (n+1))}
    (rich : broad U B) (dim : ∀ᶠ i in U, finrank k (B i)=2) (van : ∀ᶠ i in U, contained F (B i)) :
    Moving U B := by
  refine ⟨dim,rich,?_⟩
  intro a ne
  apply (U.em _).resolve_left
  intro holds
  obtain ⟨L,_,ran,sur,ker⟩ := restrictRows ne
  obtain ⟨x,hx,nz⟩ := noHyperplane irr deg ne
  obtain ⟨v,hv⟩ : x ∈ L.range := by rw [ran];exact hx
  have nonzero : linearPullback L F ≠ 0 := by
    intro e
    exact nz (by rw [←hv,← eval_linearPullback,e,map_zero])
  apply noRays hn (broadMap sur rich) _ _ _ le_rfl nonzero
  · filter_upwards [van] with i hit
    intro y hy
    rw [eval_linearPullback]
    exact hit _ fun b hb ↦ (dualDot L b y).symm.trans (hy _ ⟨b,hb,rfl⟩)
  filter_upwards [dim,holds] with i rk ha
  let f := (dualRows L).comp (B i).subtype
  have range : (B i).map (dualRows L) = f.range := by simp [f,LinearMap.range_comp]
  have mem : (⟨a,ha⟩ : B i) ∈ f.ker := by
    change a ∈ (dualRows L).ker
    rw [ker];exact Submodule.mem_span_singleton_self _
  have pos : 1 ≤ finrank k f.ker :=
    (finrank_span_singleton (show (⟨a,ha⟩ : B i) ≠ 0 by
      intro eq;exact ne (congrArg Subtype.val eq))).symm.le.trans
      (Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem ..).mpr mem))
  have d := f.finrank_range_add_finrank_ker
  rw [range]
  omega

end DimensionGrowth.SharpTest

