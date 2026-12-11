/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.ZeroCentreEndpoint

/-! The two moving scalar coordinates above the zero level. Over a
fixed-U curve one scalar remains, and over the full plane two remain. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

private def clearedCentreChart (M : NormalForms k t f) (p : Vec k t) : Chart k (t+2) :=
  let b : Poly k (t+2) := X ((0:Fin 2).natAdd t)
  let r : Poly k (t+2) := X ((1:Fin 2).natAdd t)
  let arg (i : Fin t) : Poly k (t+2) := (b+r)*X (i.castAdd 2)+r*C (p i)
  ⟨List.ofFn (fun i : Fin f ↦ aeval arg (M.outputs i)),[b+r]⟩

private theorem clearedCentreChart_mem (M : NormalForms k t f) (p : Vec k t) (z : Vec k (t+2)) :
    let b := back z 0; let r := back z 1
    z ∈ (clearedCentreChart M p).carrier ↔ M.mapValue ((b+r) • front z + r • p) = 0 ∧ b+r ≠ 0 := by
  intro b r
  let arg (i : Fin t) : Poly k (t+2) :=
    (X ((0:Fin 2).natAdd t)+X ((1:Fin 2).natAdd t))*X (i.castAdd 2)+X ((1:Fin 2).natAdd t)*C (p i)
  have val (P : Poly k t) : eval z (aeval arg P) = eval ((b+r) • front z + r • p) P := by
    change aeval (R := k) z (aeval arg P) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    exact congrArg (fun x ↦ eval x P) (funext fun i ↦ by simp [arg,front,back,b,r])
  change (∀ P ∈ List.ofFn (fun i ↦ aeval arg (M.outputs i)), eval z P = 0) ∧
    (∀ P ∈ [X ((0:Fin 2).natAdd t)+X ((1:Fin 2).natAdd t)], eval z P ≠ 0) ↔ _
  simp only [List.forall_mem_ofFn_iff,val,List.mem_singleton,forall_eq,map_add,eval_X]
  apply and_congr_left
  intro _
  exact ⟨fun h ↦ funext h,fun h i ↦ congrFun h i⟩

/-- At any fixed scalar pair in the open, the source of the change of
coordinates embeds as an affine translate and dilate of H^{-1}(0). -/
private theorem clearedCentreChart_slice (M : NormalForms k t f) (p : Vec k t) (d : ℕ)
    (hd : dimAtMost (M.fiber 0) d) (a : Vec k 2) :
    dimAtMost {x | Fin.append x a ∈ (clearedCentreChart M p).carrier} d := by
  let s := a 0+a 1
  let G (i : Fin t) : Poly k (t+0) := C s⁻¹*(X (i.castAdd 0)-C (a 1*p i))
  have sub : {x | Fin.append x a ∈ (clearedCentreChart M p).carrier} ⊆ parametrizedImage (M.fiber 0) G := by
    intro x hx
    obtain ⟨root,ns⟩ := (clearedCentreChart_mem M p _).mp hx
    have head : front (Fin.append x a) = x := funext (Fin.append_left x a)
    have tailEq : back (Fin.append x a) = a := funext (Fin.append_right x a)
    rw [head,tailEq] at root
    rw [tailEq] at ns
    refine ⟨s • x+a 1 • p,root,Fin.elim0,?_⟩
    funext i
    simp only [G,map_mul,map_sub,eval_C,eval_X,Fin.append_left,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      add_sub_cancel_right,inv_mul_cancel_left₀ (show s ≠ 0 from ns)]
  exact dimAtMost_of_affineDim_le _ ((affineDim_mono sub).trans ((parametrizedImage_dimension (M.fiber 0) G).trans
    (by simpa only [Nat.cast_zero,add_zero] using affineDim_le_of_dimAtMost hd)))

/-- A scalar chart of dimension s and a zero level of dimension d give
a joint bound d+s in the original endpoint coordinates. -/
theorem zeroCentreEndpointFiber_dimension_over_scalars [IsAlgClosed k] (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) (d s : ℕ) (B : Chart k 2)
    (hd : dimAtMost (M.fiber 0) d) (hs : dimAtMost B.carrier s)
    (contains : ∀ z ∈ zeroCentreEndpointFiber M p v, back z ∈ B.carrier) :
    dimAtMost (zeroCentreEndpointFiber M p v) (d+s:ℕ) := by
  let U := clearedCentreChart M p
  let V := U.meet (B.pullCoordinates (Fin.natAdd t))
  have member (z : Vec k (t+2)) : z ∈ V.carrier ↔ z ∈ U.carrier ∧ back z ∈ B.carrier := by
    rw [Chart.meet_mem,Chart.pullCoordinates_mem]
    rfl
  have sub : zeroCentreEndpointFiber M p v ⊆ V.carrier := fun z hz ↦ (member z).mpr
    ⟨(clearedCentreChart_mem M p z).mpr ⟨zeroCentre_clearedValue M p v hz,right_ne_zero_of_mul hz.1.1⟩,contains z hz⟩
  obtain ⟨b,hb⟩ := V.exists_bound
  rw [Nat.add_comm d s]
  apply dimAtMost_subset sub
  exact incidence_dimension_over_tail _ ⟨_,Chart.complexity_carrier hb⟩ B.carrier hs
    (fun z hz ↦ ((member z).mp hz).2) fun a ↦ dimAtMost_subset (fun x hx ↦ ((member _).mp hx).1)
      (clearedCentreChart_slice M p d hd a)

/-- The zero-centre branch above H(p) ≠ 0 has dimension at most d+1. -/
theorem zeroCentreEndpointFiber_fixedU_dimAtMost [IsAlgClosed k] (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) (d : ℕ) (hp : M.mapValue p ≠ 0) (hd : dimAtMost (M.fiber 0) d) :
    dimAtMost (zeroCentreEndpointFiber M p v) (d+1:ℕ) := by
  rcases (zeroCentreEndpointFiber M p v).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · exact Or.inl empty
  let u := (back x 0)*(back x 1)/(back x 0+back x 1)
  let B : Chart k 2 := ⟨[X 0*X 1-C u*(X 0+X 1)],[]⟩
  have eq : B.carrier = zeroCentreScalarCurve u := by
    ext a
    simp [B,Chart.carrier,zeroCentreScalarCurve,sub_eq_zero]
  exact zeroCentreEndpointFiber_dimension_over_scalars M p v d 1 B hd (eq ▸ zeroCentreScalarCurve_dimAtMost u)
    (fun _ hz ↦ eq ▸ zeroCentre_uniqueScalar M p v hp hx hz)

/-- Allowing U to vary costs at most two scalar dimensions in total. -/
theorem zeroCentreEndpointFiber_freeU_dimAtMost [IsAlgClosed k] (M : NormalForms k t f)
    (p : Vec k t) (v : Vec k f) (d : ℕ) (hd : dimAtMost (M.fiber 0) d) :
    dimAtMost (zeroCentreEndpointFiber M p v) (d+2:ℕ) := by
  let B : Chart k 2 := ⟨[],[]⟩
  have eq : B.carrier = Set.univ := by ext x; simp [B,Chart.carrier]
  exact zeroCentreEndpointFiber_dimension_over_scalars M p v d 2 B hd
    (eq ▸ Or.inr ⟨2,affineDim_univ 2,le_rfl⟩) (fun _ _ ↦ eq ▸ Set.mem_univ _)

end DimensionGrowth
