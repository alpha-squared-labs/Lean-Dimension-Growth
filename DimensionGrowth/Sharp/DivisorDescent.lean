/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.NormalProjection
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {k : Type} [Field k] {n m : ℕ} {ι : Type} {U : Ultrafilter ι}
  {A : ι → Submodule k (Vec k n)}

def contained (G : Poly k n) (S : Submodule k (Vec k n)) :=
  ∀ x, kills S x → eval x G = 0

theorem pushFactor [Infinite k] {L : Vec k m →ₗ[k] Vec k n}
    {S T : Submodule k (Vec k n)} {h a : Vec k n} (ker : (dualRows L).ker = k ∙ h)
    (dis : Disjoint S T) (mem : h ∈ S) (inS : a ∈ S) (ind : a ∉ k ∙ h)
    {G : Poly k n} {Q : Poly k m}
    (eq : linearPullback L G = linForm (dualRows L a) * Q) (van : contained G T) :
    contained Q (T.map (dualRows L)) := by
  have free : dualRows L a ∉ T.map (dualRows L) := by
    rintro ⟨v,hv,e⟩
    have diff : a-v ∈ k ∙ h := by rw [←ker,LinearMap.mem_ker,map_sub,e,sub_self]
    have vs : v ∈ S := by
      simpa using S.sub_mem inS (((Submodule.span_singleton_le_iff_mem ..).mpr mem) diff)
    exact ind (by simpa [Submodule.disjoint_def.mp dis v vs hv] using diff)
  apply cancelLinear free
  intro x hx
  rw [← evLin,← map_mul,←eq,eval_linearPullback]
  exact van _ fun b hb ↦ (dualDot L b x).symm.trans (hx _ ⟨b,hb,rfl⟩)

theorem cutDegree [Infinite k] {G : Poly k (n+1)} {b : ℕ} (deg : G.totalDegree ≤ b+1)
    {S : Submodule k (Vec k (n+1))} (van : contained G S)
    {h a z : Vec k (n+1)} (span : S = (k ∙ h) ⊔ (k ∙ a))
    (ind : a ∉ k ∙ h) (hz : h ⬝ᵥ z = 0) (nz : eval z G ≠ 0)
    {L : Vec k n →ₗ[k] Vec k (n+1)} (ran : L.range = (dotProductEquiv k _ h).ker)
    (ker : (dualRows L).ker = k ∙ h) :
    ∃ Q : Poly k n, linearPullback L G = linForm (dualRows L a) * Q ∧ Q ≠ 0 ∧ Q.totalDegree ≤ b := by
  have nonzero : linearPullback L G ≠ 0 := by
    obtain ⟨x,eq⟩ : z ∈ L.range := by rw [ran]; exact hz
    intro e
    exact nz (by rw [←eq,←eval_linearPullback,e,map_zero])
  have an : dualRows L a ≠ 0 := by unfold Ne; rw [←LinearMap.mem_ker,ker];exact ind
  obtain ⟨Q,eq⟩ := linForm_dvd_of_vanish _ an (linearPullback L G) (by
    intro x hx
    rw [dualDot] at hx
    rw [eval_linearPullback]
    apply van
    intro w hw
    rw [span] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have z0 : h ⬝ᵥ L x = 0 := by
      have m : L x ∈ L.range := ⟨x,rfl⟩
      rw [ran] at m
      exact m
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,hx,z0,smul_zero,smul_zero,zero_add])
  have nq : Q ≠ 0 := by intro e;exact nonzero (by rw [eq,e,mul_zero])
  have size := (linearPullback_totalDegree_le L G).trans deg
  rw [eq,totalDegree_mul_of_isDomain (linNz an) nq,linDeg an] at size
  exact ⟨Q,eq,nq,by omega⟩


end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest

def Claim.sharpDivisorDescent : Prop :=
  ∀ {k : Type} [Field k] [Infinite k] (b n : ℕ), b+4 ≤ n →
    ∀ {ι : Type} (U : Ultrafilter ι) (A : ι → Submodule k (Vec k n)) (G : Poly k n),
      Moving U A → G.totalDegree ≤ b → G ≠ 0 → ¬ ∀ᶠ i in U, contained G (A i)

theorem Result.sharpDivisorDescent : Claim.sharpDivisorDescent := by
  intro k _ _ b
  induction b with
  | zero =>
    intro n _ ι U A G _ deg nz many
    obtain ⟨i,hit⟩ := many.exists
    have z := hit 0 (fun _ _ ↦ dotProduct_zero _)
    apply nz
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero deg)
    rw [eq,eval_C] at z
    exact eq.trans (by rw [z,map_zero])
  | succ b ih =>
    rintro (_|n) hn
    · omega
    intro ι U A G move deg nz many
    obtain ⟨P,small,reg,after⟩ := sharpNormalQuotient move (by omega)
    obtain ⟨i,hit,dim,notin⟩ := (many.and (move.two.and
      (move.escapes P (properRank (by omega))))).exists
    obtain ⟨a,ha,h,hh,out,sep,eq,z,v,nz'⟩ := twoChoose dim notin G nz
    have ne : h ≠ 0 := by rintro e;exact out (e.symm ▸ P.zero_mem)
    obtain ⟨L,_,ran,sur,ker⟩ := restrictRows ne
    obtain ⟨Q,fac,nq,smallQ⟩ := cutDegree deg hit eq sep v nz' ran ker
    apply ih n (by omega) U _ Q (after h out _ sur ker) smallQ nq
    filter_upwards [many,reg _ dim notin] with j hj dis
    exact pushFactor ker dis hh ha sep fac hj

end DimensionGrowth
