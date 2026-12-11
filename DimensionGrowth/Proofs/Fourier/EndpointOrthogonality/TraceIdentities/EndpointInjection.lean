/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.FiniteModels
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Both nonzero endpoint values recover the scalars. Fixing those scalars
and translating the normal coordinates gives a fibre of the quadratic map. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

/-- The endpoint frequency map separates points of every masked fibre. -/
theorem twoEndpointFiber_injOn (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) :
    Set.InjOn (fun z : Vec k (t+2) ↦ ((back z 1) • M.mapValue (front z+p),front z))
      (twoEndpointFiber M p v) := by
  intro x hx z hz eq
  have head : front x = (front z : Vec k t) := congrArg Prod.snd eq
  have endpoint : (back x 1) • M.mapValue (front x+p) = (back z 1) • M.mapValue (front z+p) :=
    congrArg Prod.fst eq
  rw [head] at endpoint
  have right : back x 1 = (back z 1 : k) := smul_left_injective k hz.2.2.1 endpoint
  have both := hx.2.2.2.trans hz.2.2.2.symm
  rw [head, right] at both
  have left : back x 0 = (back z 0 : k) := smul_left_injective k hz.2.1 (add_right_cancel both)
  have tailEq : back x = (back z : Vec k 2) := funext fun i ↦ by fin_cases i <;> assumption
  calc x = Fin.append (front x : Vec k t) (back x : Vec k 2) := Fin.append_castAdd_natAdd.symm
    _ = Fin.append (front z) (back z) := by rw [head, tailEq]
    _ = z := Fin.append_castAdd_natAdd

/-- Interpolation of a homogeneous quadratic on an affine line, also in characteristic two. -/
theorem quadratic_endpoint_interpolation {P : Poly k t} (hom : P.IsHomogeneous 2)
    (x p : Vec k t) (u : k) :
    eval (x + u • p) P = (1-u)*eval x P + u*eval (x+p) P - u*(1-u)*eval p P := by
  have linear {L : Poly k t} (hL : L.IsHomogeneous 1) (a : k) :
      eval (x + a • p) L = eval x L + a*eval p L := by
    obtain ⟨c,rfl⟩ := homogeneous_one hL
    simp only [linForm, map_sum, map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  let L := homogeneousSubmodule (Fin t) k 1
  have mem : P ∈ L*L := by
    rw [← pow_two, show L^2 = _ from homogeneousSubmodule_one_pow k 2]
    exact hom
  apply Submodule.mul_induction_on (C := fun Q ↦ eval (x+u • p) Q =
    (1-u)*eval x Q + u*eval (x+p) Q - u*(1-u)*eval p Q) mem
  · intro A hA B hB
    have a := linear hA (1:k)
    have b := linear hB (1:k)
    simp only [one_smul, one_mul] at a b
    rw [map_mul, map_mul, map_mul, map_mul, linear hA, linear hB, a, b]
    ring
  · intro A B a b
    simp only [map_add]
    rw [a,b]
    ring

/-- Clearing b+r in the translated centre preserves the original two
scalars. The output is -(b+r)v-br H(p), including in characteristic two. -/
theorem twoEndpoint_clearedCentre (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    {z : Vec k (t+2)} (hz : z ∈ twoEndpointFiber M p v) :
    let b := back z 0; let r := back z 1
    M.mapValue ((b+r) • front z + r • p) = -((b+r) • v + (b*r) • M.mapValue p) := by
  let b : k := back z 0
  let r : k := back z 1
  let σ := b+r
  let x : Vec k t := front z
  have ns : σ ≠ 0 := right_ne_zero_of_mul hz.1
  let u := r/σ
  have ru : σ*u = r := by dsimp only [u]; field_simp
  have bu : σ*(1-u) = b := by rw [mul_sub,mul_one,ru]; dsimp only [σ]; ring
  have centre : σ • x + r • p = σ • (x + u • p) := by rw [smul_add,smul_smul,ru]
  funext i
  have he := congrFun hz.2.2.2 i
  change b*eval x (M.outputs i) + r*eval (x+p) (M.outputs i) = -(v i) at he
  let P := M.outputs i
  change eval (σ • x+r • p) P = -(σ*v i + b*r*eval p P)
  rw [centre,(M.quadratic i).eval_smul,quadratic_endpoint_interpolation (M.quadratic i)]
  change σ^2*((1-u)*eval x P + u*eval (x+p) P-u*(1-u)*eval p P) = _
  calc
    _ = σ*((σ*(1-u))*eval x P + (σ*u)*eval (x+p) P) -
        (σ*(1-u))*(σ*u)*eval p P := by ring
    _ = _ := by rw [bu,ru,he]; ring

private def endpointEquationChart (M : NormalForms k t f) (p : Vec k t) (v : Vec k f) : Chart k (t+2) :=
  let b : Poly k (t+2) := X ((0:Fin 2).natAdd t)
  let r : Poly k (t+2) := X ((1:Fin 2).natAdd t)
  let shifted (i : Fin t) : Poly k (t+2) := X (i.castAdd 2) + C (p i)
  ⟨List.ofFn (fun i : Fin f ↦ b*rename (Fin.castAdd 2) (M.outputs i) + r*aeval shifted (M.outputs i) + C (v i)),
    [b+r]⟩

private theorem endpointEquationChart_mem (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    (z : Vec k (t+2)) : z ∈ (endpointEquationChart M p v).carrier ↔
    (back z 0) • M.mapValue (front z) + (back z 1) • M.mapValue (front z+p) = -v ∧
    back z 0 + back z 1 ≠ 0 := by
  have shift (P : Poly k t) :
      eval z (aeval (fun i : Fin t ↦ (X (i.castAdd 2) + C (p i) : Poly k (t+2))) P) =
        eval (front z+p) P := by
    change aeval (R := k) z (aeval _ P) = _
    rw [comp_aeval_apply, aeval_eq_eval]
    apply congrArg (fun w : Vec k t ↦ eval w P)
    funext i
    simp [front]
  simp only [endpointEquationChart, Chart.carrier, Set.mem_ofPred_eq, List.forall_mem_ofFn_iff,
    List.mem_singleton, forall_eq, map_add, map_mul, eval_X, eval_C, eval_rename, shift]
  apply and_congr_left
  intro _
  rw [funext_iff]
  simp only [back, NormalForms.mapValue, Function.comp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.neg_apply, add_eq_zero_iff_eq_neg]
  rfl

/-- At fixed scalars with nonzero sum, translating the centre gives a
fibre of the original quadratic map, including its zero level. -/
theorem quadraticEndpointEquation_dimension [IsAlgClosed k] (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) {d : ℕ} (fib : ∀ y, affineDim (M.fiber y) ≤ d)
    (S : Set (Vec k (t+2))) (members : ∀ z ∈ S,
      back z 0 • M.mapValue (front z) + back z 1 • M.mapValue (front z+p) = -v ∧
      (back z 0 + back z 1 : k) ≠ 0) : dimAtMost S ((2+d : ℕ) : ℤ) := by
  let U := endpointEquationChart M p v
  apply dimAtMost_subset (T := U.carrier)
  · exact fun x hx ↦ (endpointEquationChart_mem M p v x).mpr (members x hx)
  obtain ⟨b,hb⟩ := U.exists_bound
  apply incidence_dimension_over_tail (d := 2) (e := d) _ ⟨_, Chart.complexity_carrier hb⟩ Set.univ
    (Or.inr ⟨2, affineDim_univ 2, le_rfl⟩) (fun _ _ ↦ Set.mem_univ _)
  intro a
  let u := a 1 / (a 0 + a 1)
  let y : Vec k f := fun i ↦ -(v i)/(a 0 + a 1) - u*(1-u)*M.mapValue p i
  let out (i : Fin t) : Poly k (t+0) := X (i.castAdd 0) - C (u*p i)
  have sub : {x | Fin.append x a ∈ U.carrier} ⊆ parametrizedImage (M.fiber y) out := by
    intro x hx
    obtain ⟨eq,nonzero⟩ := (endpointEquationChart_mem M p v _).mp hx
    have head : front (Fin.append x a) = x := funext (Fin.append_left x a)
    have tailEq : back (Fin.append x a) = a := funext (Fin.append_right x a)
    rw [head,tailEq] at eq
    rw [tailEq] at nonzero
    refine ⟨x+u • p, ?_, Fin.elim0, ?_⟩
    · change M.mapValue (x+u • p) = y
      funext i
      have eqi := congrFun eq i
      change a 0 * eval x (M.outputs i) + a 1 * eval (x+p) (M.outputs i) = -(v i) at eqi
      change eval _ (M.outputs i) = _
      rw [quadratic_endpoint_interpolation (M.quadratic i)]
      change _ = -(v i)/(a 0 + a 1) - _
      rw [← eqi]
      congr 1
      dsimp only [u]
      field_simp [nonzero]
      ring
    · funext i
      simp [out, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  apply dimAtMost_of_affineDim_le
  exact (affineDim_mono sub).trans ((parametrizedImage_dimension (M.fiber y) out).trans
    (by simpa only [Nat.cast_zero, add_zero] using fib y))

theorem twoEndpointFiber_dimAtMost [IsAlgClosed k] (M : NormalForms k t f) (p : Vec k t) (v : Vec k f)
    (fib : ∀ y, affineDim (M.fiber y) ≤ 1) : dimAtMost (twoEndpointFiber M p v) 3 :=
  quadraticEndpointEquation_dimension M p v (d:=1) (by simpa using fib) _
    fun _ hx ↦ ⟨hx.2.2.2,right_ne_zero_of_mul hx.1⟩

/-- The geometric content of the endpoint inference over every algebraically closed field. -/
theorem twoEndpointGeometry : Claim.endpointInjection :=
  fun _ _ _ _ _ M p v ↦ ⟨twoEndpointFiber_injOn M p v, fun _ ↦ twoEndpointFiber_dimAtMost M p v⟩

end DimensionGrowth
