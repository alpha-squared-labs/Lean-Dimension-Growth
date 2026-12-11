/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityScalarLevelOrthogonality

/-! Eliminate the original scalar coordinates of `Claim.nonsplitOrthogonality` over each finite
extension, keeping the spatial mask and the linear character on it. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.EndpointOrthogonality
variable {k : Type} [Field k] {n f t : ℕ} (E : Endpoint k n f t)

/-- The original spatial mask, intersected with the simultaneous zero
locus of a list of ground-field polynomials. -/
def scalarLevelSet (h : Vec k n) (pair : Bool) (levels : List (Poly k n)) : Set (Vec (Alg k) n) :=
  {x | (x ∈ E.openSet ∧ (pair=true → x+extendVec (algebraMap k (Alg k)) h ∈ E.openSet)) ∧
    ∀ P ∈ levels, eval x (geometric P)=0}

theorem scalarLevelSet_invariant (h : Vec k n) (pair : Bool) (levels : List (Poly k n))
    (g : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) n) :
    extendVec g.toRingHom x ∈ scalarLevelSet E h pair levels ↔ x ∈ scalarLevelSet E h pair levels := by
  let h' := extendVec (algebraMap k (Alg k)) h
  have shift : extendVec g.toRingHom x+h'=extendVec g.toRingHom (x+h') := by
    funext i
    exact ((g.map_add _ _).trans (congrArg (g (x i)+·) (g.commutes (h i)))).symm
  have val (P : Poly k n) : eval (extendVec g.toRingHom x) (geometric P) = g (eval x (geometric P)) := by
    have coeff : MvPolynomial.map g.toRingHom (geometric P)=geometric P := by
      rw [geometric,MvPolynomial.map_map]
      exact congrArg (fun a : k →+* Alg k ↦ MvPolynomial.map a P) (RingHom.ext g.commutes)
    exact (congrArg (eval (extendVec g.toRingHom x)) coeff.symm).trans (MvPolynomial.map_eval g.toRingHom x _).symm
  change ((_ ∧ (pair=true → extendVec g.toRingHom x+h'∈_)) ∧ _) ↔ ((_ ∧ _) ∧ _)
  simp only [shift,E.descent,val,map_eq_zero]
  rfl

variable {L : Type} [Field L] [Fintype L] [Algebra k L] [FiniteDimensional k L]

/-- On every extension the original scalar trace is an explicit linear
combination of spatial traces with the original linear phase. -/
theorem originalScalarLevelTrace [Fintype k] (j : L →ₐ[k] Alg k) (h l : Vec k n)
    (pair : Bool) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    let Z := fun (ps : List (Poly k n)) ↦
      extensionSum (polynomialPhase (scalarLevelSet E h pair ps) (linForm l)) j ψ 0
    let q : ℂ := Fintype.card L
    let G := affineTranslate h E.F
    extensionSum (E.originalScalarPhase h l pair) j ψ 0 =
      if pair then q^2*Z [E.F,G] - q*Z [E.F] - q*Z [G] - q*Z [E.F-G] + 2*Z []
      else q*Z [E.F] - Z [] := by
  classical
  dsimp only
  let χ := extendChar (E:=L) ψ
  have nχ : χ≠1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
    obtain ⟨b,hb⟩ := Algebra.trace_surjective k L a
    exact AddChar.ne_one_iff.mpr ⟨b,by simpa [χ,extendChar,hb] using ha⟩
  let V (x : Vec L n) (P : Poly k n) := eval x (MvPolynomial.map (algebraMap k L) P)
  let G := affineTranslate h E.F
  let B (x : Vec L n) := extendVec j.toRingHom x ∈ E.openSet ∧
    (pair=true → extendVec j.toRingHom x+extendVec (algebraMap k (Alg k)) h ∈ E.openSet)
  have val (x : Vec L n) (P : Poly k n) : eval (extendVec j.toRingHom x) (geometric P)=j (V x P) := by
    have coeff : MvPolynomial.map j.toRingHom (MvPolynomial.map (algebraMap k L) P)=geometric P := by
      rw [MvPolynomial.map_map]
      exact congrArg (fun a : k →+* Alg k ↦ MvPolynomial.map a P) (RingHom.ext j.commutes)
    rw [←coeff]
    exact (MvPolynomial.map_eval ..).symm
  have read (x : Vec L n) (ps : List (Poly k n)) :
      extendVec j.toRingHom x ∈ scalarLevelSet E h pair ps ↔ B x ∧ ∀ P ∈ ps, V x P=0 := by
    simp only [scalarLevelSet,Set.mem_ofPred_eq,val,map_eq_zero,B]
  have dom (x : Vec L n) (b r : L) : extendVec j.toRingHom (Fin.append ![b,r] x) ∈ E.originalScalarDomain h pair ↔
      scalars pair b r ∧ B x := by
    let y := extendVec j.toRingHom (Fin.append ![b,r] x)
    have head (i : Fin 2) : front (n:=n) y i=j (![b,r] i) := congrArg j (Fin.append_left ..)
    have tail : back (m:=2) y=extendVec j.toRingHom x := funext fun i ↦ congrArg j (Fin.append_right ..)
    change (scalars pair (front y 0) (front y 1) ∧ back y∈_ ∧ _) ↔ _
    rw [head,head,tail]
    cases pair <;> simp [scalars,B,←map_add]
  have value (x : Vec L n) (b r : L) :
      eval (Fin.append ![b,r] x) (MvPolynomial.map (algebraMap k L) (E.originalScalarPolynomial h l)) =
      b*V x E.F+r*V x G+V x (linForm l) := by
    have tail : Fin.append ![b,r] x ∘ Fin.natAdd 2=x := funext (Fin.append_right ![b,r] x)
    simp [Endpoint.originalScalarPolynomial,MvPolynomial.map_rename,eval_rename,tail,V,G]
  let indices : (Vec L n × (L × L)) ≃ Vec L (2+n) :=
    ((Equiv.refl _).prodCongr (finTwoArrowEquiv L).symm).trans ((Equiv.prodComm _ _).trans (Fin.appendEquiv 2 n))
  rw [Endpoint.originalScalarPhase,polynomialPhase_extensionSum,←indices.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ x : Vec L n, ∑ b : L, ∑ r : L, if extendVec _ (Fin.append ![b,r] x) ∈ E.originalScalarDomain h pair
    then χ (eval (Fin.append ![b,r] x) _) else 0) = _
  simp_rw [dom,value,polynomialPhase_extensionSum,read]
  have factor (x : Vec L n) (bx : B x) (b r : L) :
      (if scalars pair b r ∧ B x then χ (b*V x E.F+r*V x G+V x (linForm l)) else 0) =
      (if scalars pair b r then χ (b*V x E.F+r*V x G) else 0)*χ (V x (linForm l)) := by
    by_cases s : scalars pair b r <;> simp [s,bx,AddChar.map_add_eq_mul]
  have diff (x : Vec L n) : V x (E.F-G)=V x E.F-V x G := by simp [V]
  cases pair <;> simp only [Bool.false_eq_true,↓reduceIte,Finset.mul_sum,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib] <;> apply Finset.sum_congr rfl <;> intro x hx
  · by_cases bx : B x
    · simp_rw [factor x bx,←Finset.sum_mul,singleScalarLevelWeight χ nχ]
      simp [bx,χ,V,sub_mul]
    · simp [bx]
  · by_cases bx : B x
    · simp_rw [factor x bx,←Finset.sum_mul,doubleScalarLevelWeight χ nχ]
      simp only [bx,true_and,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,ite_true]
      let q : ℂ := Fintype.card L
      let s := χ (V x (linForm l))
      change _ = q^2*(if V x E.F=0 ∧ V x G=0 then s else 0) -
        q*(if V x E.F=0 then s else 0) - q*(if V x G=0 then s else 0) -
        q*(if V x (E.F-G)=0 then s else 0) + 2*s
      rw [diff,sub_eq_zero]
      simp only [sub_mul,add_mul,ite_mul,mul_ite,zero_mul,mul_zero,s,q]
    · simp [bx]

end DimensionGrowth.EndpointOrthogonality
