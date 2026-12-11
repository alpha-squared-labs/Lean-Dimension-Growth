/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFiniteOrbit
import Mathlib.Tactic

/-! A single finite matrix over the character ring realizes the first N
toric exponential sums. Its entries are character values and zero, even
when the characteristic divides the degree of the common overfield. -/
@[expose] public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {k R J : Type} [Field k] [Fintype k] [CommRing R] [Fintype J]

def dworkFieldSum (χ : AddChar k R) (f : MvPolynomial J k) (E : Type) [Field E] [Fintype E]
    [Algebra k E] := ∑ x : J → Eˣ,χ (Algebra.trace k E (aeval (fun j ↦ (x j:E)) f))

def dworkExtensionSum (χ : AddChar k R) (f : MvPolynomial J k) : ℕ → R
  | 0 => 0
  | n+1 =>
    letI : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
    let E := FiniteField.Extension k (ringChar k) (n+1)
    letI := Fintype.ofFinite E
    dworkFieldSum χ f E

omit [Fintype k] in
private theorem character_sum (χ : AddChar k R) (s : ℕ → k) (m : ℕ) :
    ∏ j∈range m,χ (s j)=χ (∑ j∈range m,s j) := by
  induction m with
  | zero => simp
  | succ n ih => rw [prod_range_succ,sum_range_succ,ih,χ.map_add_eq_mul]

theorem dworkOrbit_fieldSum (χ : AddChar k R) (f : MvPolynomial J k)
    {F E : Type} [Field F] [Fintype F] [Algebra k F] [Field E] [Fintype E] [Algebra k E]
    (e : E →ₐ[k] F) (l : F →ₗ[k] k) (left : ∀ a,l (algebraMap k F a)=a) :
    let q := Fintype.card k
    let m := Module.finrank k E
    let w := fun x : J → Fˣ ↦ χ (l (aeval (fun j ↦ (x j:F)) f))
    (dworkOrbitMatrix (dworkTorusFrobMap q) w^m).trace=dworkFieldSum χ f E := by
  classical
  let q := Fintype.card k
  let m := Module.finrank k E
  let σ := dworkTorusFrobMap (F:=F) (J:=J) q
  let w (x : J → Fˣ) := χ (l (aeval (fun j ↦ (x j:F)) f))
  let emb := dworkTorusEmbed (J:=J) e.toRingHom
  change (dworkOrbitMatrix σ w^m).trace=_
  rw [dworkOrbitMatrix_trace]
  symm
  unfold dworkFieldSum
  have fixed := dworkTorus_fixed (J:=J) e.toRingHom q m (Module.card_eq_pow_finrank (K:=k) (V:=E))
  apply sum_bij (fun y _ ↦ emb y)
  · intro y _; exact mem_filter.mpr ⟨mem_univ _,(fixed _).mpr ⟨y,rfl⟩⟩
  · intro y _ z _ eq
    funext j; apply Units.ext; apply e.injective
    exact congrArg (fun t : J → Fˣ ↦ (t j:F)) eq
  · intro x hx; obtain ⟨y,hy⟩ := (fixed x).mp (mem_filter.mp hx).2; exact ⟨y,mem_univ _,hy⟩
  · intro y _
    let a := aeval (fun j ↦ (y j:E)) f
    have val (i : ℕ) : aeval (fun j ↦ ((σ^[i] (emb y) j):F)) f=e a^(q^i) := by
      let φ := (FiniteField.frobeniusAlgHom k F)^i
      have ev (t : F) : φ t=t^(q^i) := by
        simp [φ,AlgHom.coe_pow,FiniteField.coe_frobeniusAlgHom,pow_iterate,q]
      rw [←ev,show e a=aeval (fun j ↦ e (y j:E)) f from comp_aeval_apply _ e f,comp_aeval_apply]
      apply congrArg (fun t : J → F ↦ aeval t f)
      funext j
      simp [σ,dworkTorusFrobMap_iterate,emb,dworkTorusEmbed,ev]
    have tr := congrArg e (FiniteField.algebraMap_trace_eq_sum_pow k E a)
    simp only [AlgHom.commutes,map_sum,map_pow,Nat.card_eq_fintype_card] at tr
    change χ (Algebra.trace k E a) = ∏ i∈range m,χ (l (aeval (fun j ↦ ((σ^[i] (emb y) j):F)) f))
    simp_rw [val]
    rw [character_sum,←map_sum,←tr,left]

theorem dworkFiniteTraceModel (χ : AddChar k R) (f : MvPolynomial J k) (N : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (M : Matrix I I R),
      ∀ i<N,(M^(i+1)).trace=dworkExtensionSum χ f (i+1) := by
  let p := ringChar k
  letI : Fact p.Prime := ⟨CharP.char_is_prime k _⟩
  letI : NeZero N.factorial := ⟨Nat.factorial_ne_zero _⟩
  let F := FiniteField.Extension k p N.factorial
  letI := Fintype.ofFinite F
  let a := Algebra.linearMap k F
  obtain ⟨l,hl⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap k F).injective)
  let w (x : J → Fˣ) := χ (l (aeval (fun j ↦ (x j:F)) f))
  refine ⟨J → Fˣ,inferInstance,inferInstance,dworkOrbitMatrix (dworkTorusFrobMap (Fintype.card k)) w,?_⟩
  intro i hi
  let E := FiniteField.Extension k p (i+1)
  letI := Fintype.ofFinite E
  have rank : Module.finrank k E=i+1 := FiniteField.finrank_extension k p _
  have divides : Module.finrank k E ∣ Module.finrank k F := by
    rw [rank,FiniteField.finrank_extension k p _]
    exact Nat.dvd_factorial (Nat.succ_pos i) hi
  obtain ⟨e⟩ := FiniteField.nonempty_algHom_of_finrank_dvd divides
  have trace := dworkOrbit_fieldSum χ f e l (fun x ↦ DFunLike.congr_fun hl x)
  change (dworkOrbitMatrix (dworkTorusFrobMap (Fintype.card k)) w^(i+1)).trace=dworkFieldSum χ f E
  exact (congrArg (fun m : ℕ ↦ (dworkOrbitMatrix (dworkTorusFrobMap (Fintype.card k)) w^m).trace) rank.symm).trans trace

end DimensionGrowth.BettiPhaseGraph
