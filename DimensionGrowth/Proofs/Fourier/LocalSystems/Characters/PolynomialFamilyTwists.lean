/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Local
public import DimensionGrowth.Statements.Analytic
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointFreePhase

/-! Bounded polynomial additive twists on a moving constructible mask.
The complexity bound and the exceptional locus apply to the joint base
and frequency parameters. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {p n m : ℕ}

private theorem mapAppend {l : Type} [Field l] (φ : k →+* l) {a b : ℕ}
    (x : Vec k a) (y : Vec k b) :
    extendVec φ (Fin.append x y)=Fin.append (extendVec φ x) (extendVec φ y) := by
  funext i
  cases i using Fin.addCases <;> simp [extendVec]

private theorem eval_geometric_conjugate {a : ℕ} (σ : Alg k ≃ₐ[k] Alg k)
    (x : Vec (Alg k) a) (Q : Poly k a) :
    eval (extendVec σ.toRingHom x) (geometric Q)=σ (eval x (geometric Q)) := by
  have fixed : σ.toRingHom.comp (algebraMap k (Alg k))=algebraMap k (Alg k) :=
    RingHom.ext fun a ↦ σ.commutes a
  have eq := MvPolynomial.map_eval σ.toRingHom x (geometric Q)
  rw [geometric,MvPolynomial.map_map,fixed] at eq
  exact eq.symm

/-- A single complexity bound for the domain, value graph and unit
graph of a polynomial twist family. The mask may depend on the original
parameter z and is independent of its dual frequency w. -/
theorem polynomialTwists_size (p n m b d : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (T : Twists k p n m), T.unit=1 →
      complexity (joint T.domain) b → T.phase.totalDegree≤d → (∀ i,(T.outputs i).totalDegree≤d) →
      (∀ (σ : Alg k ≃ₐ[k] Alg k) z x, extendVec σ.toRingHom x∈T.domain (extendVec σ.toRingHom z) ↔ x∈T.domain z) →
      T.size B := by
  let N := (p+m)+n
  let U := N+b
  obtain ⟨a,graphs⟩ := polynomialGraph_complexity N U (1+d)
  let B := max (max U a) (1+d)
  refine ⟨B,?_⟩
  intro k _ T unit mask deg out stable
  let K := Alg k
  let select : Fin (p+n) → Fin N := Fin.addCases (fun i ↦ (i.castAdd m).castAdd n) (Fin.natAdd (p+m))
  let L := LinearMap.funLeft K K select
  let W := L ⁻¹' joint T.domain
  have domain : complexity W U := complexity_linearPullback L mask
  have take (y : Vec K N) : L y=Fin.append (front (n:=m) (front (n:=n) y)) (back (m:=p+m) y) := by
    funext i
    cases i using Fin.addCases <;> simp [L,select,front,back,-Fin.natAdd_eq_addNat]
  let R := linearPullback L (geometric T.phase) +
    ∑ i, X ((i.natAdd p).castAdd n)*linearPullback L (geometric (T.outputs i))
  have pullDegree (Q : Poly k (p+n)) (hq : Q.totalDegree≤d) :
      (linearPullback L (geometric Q)).totalDegree≤d := (linearPullback_totalDegree_le L _).trans
    (by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using hq)
  have dr : R.totalDegree≤1+d := (totalDegree_add ..).trans (max_le
    ((pullDegree _ deg).trans (by omega)) (totalDegree_finsetSum_le fun i _ ↦
      (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X ..).le (pullDegree _ (out i)))))
  have value (y : Vec K N) : T.family.value (front (n:=n) y) (back (m:=p+m) y)=eval y R := by
    simp only [R,map_add,map_sum,map_mul,eval_X,eval_linearPullback,take,Twists.family,Twists.D,dot]
    rfl
  have ku (z : Vec K (p+m)) (u : Vec K n) : T.family.unit z u=1 := by
    simp [Twists.family,unit,geometric]
  have uval (y : Vec K N) : T.family.unit (front (n:=n) y) (back (m:=p+m) y)=eval y 1 := by rw [ku,map_one]
  have leU : U≤B := (le_max_left U a).trans (le_max_left ..)
  have lea : a≤B := (le_max_right U a).trans (le_max_left ..)
  have led : d≤B := (Nat.le_add_left _ _).trans (le_max_right ..)
  refine ⟨deg.trans led,fun i ↦ (out i).trans led,by simp [unit],?_,?_⟩
  · have eqW : joint T.family.domain=W := by
      ext y
      change back y∈T.domain (front (front y)) ↔ back (L y)∈T.domain (front (L y))
      rw [take,show back (Fin.append (front (n:=m) (front (n:=n) y)) (back (m:=p+m) y))=back y from
        funext (Fin.append_right _ _),show front (Fin.append (front (n:=m) (front (n:=n) y)) (back (m:=p+m) y))=front (front y) from
        funext (Fin.append_left _ _)]
    unfold Phase.bounded
    rw [eqW]
    change complexity W B ∧ complexity (functionGraph W (fun y ↦ T.family.value (front y) (back y))) B ∧
      complexity (functionGraph W (fun y ↦ T.family.unit (front y) (back y))) B ∧
      regOn W (fun y ↦ T.family.value (front y) (back y)) ∧ regOn W (fun y ↦ T.family.unit (front y) (back y)) ∧ _
    simp_rw [value,uval]
    exact ⟨domain.enlarge leU,(graphs K W R domain dr).enlarge lea,(graphs K W 1 domain (by simp)).enlarge lea,
      polynomialRegOn W R,polynomialRegOn W 1,fun _ _ ↦ by simp [ku]⟩
  · intro σ z x
    refine ⟨stable σ (front z) x,fun _ ↦ ⟨?_,by simp only [ku,map_one]⟩⟩
    have pv (Q : Poly k (p+n)) :
        eval (Fin.append (front (n:=m) (extendVec σ.toRingHom z)) (extendVec σ.toRingHom x)) (geometric Q)=
        σ (eval (Fin.append (front z) x) (geometric Q)) := by
      rw [←show extendVec σ.toRingHom (Fin.append (front (n:=m) z) x)=
          Fin.append (front (n:=m) (extendVec σ.toRingHom z)) (extendVec σ.toRingHom x) from mapAppend ..]
      exact eval_geometric_conjugate σ _ _
    simp only [Twists.family,Twists.D,pv,dot,map_add,map_sum,map_mul]
    rfl

/-- The degree-one trace on the original mask, with the Kummer weight
and the prescribed base parameter and frequency. -/
theorem polynomialTwists_weightedTrace [Fintype k] (T : Twists k p n m) (ψ : AddChar k ℂ)
    (z : Vec k p) (w : Vec k m) :
    extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=
      ∑ x : Vec k n, if geomGrid (T.domain (extendVec (algebraMap k (Alg k)) z)) x then
        (quadraticChar k (eval (Fin.append z x) T.unit) : ℂ) *
          ψ (eval (Fin.append z x) T.phase + dot w (fun i ↦ eval (Fin.append z x) (T.outputs i))) else 0 := by
  let ι := Algebra.ofId k (Alg k)
  have inv (u : k) : geometricValue ι (ι u)=u := Function.leftInverse_invFun ι.injective u
  have char (a : k) : extendChar (E:=k) ψ a=ψ a := by simp [extendChar]
  have fz : front (n:=m) (extendVec ι.toRingHom (Fin.append z w))=extendVec ι.toRingHom z :=
    funext fun i ↦ congrArg ι (Fin.append_left z w i)
  have bw : back (m:=p) (extendVec ι.toRingHom (Fin.append z w))=extendVec ι.toRingHom w :=
    funext fun i ↦ congrArg ι (Fin.append_right z w i)
  have read (x : Vec k n) (Q : Poly k (p+n)) :
      eval (Fin.append (extendVec ι.toRingHom z) (extendVec ι.toRingHom x)) (geometric Q)=ι (eval (Fin.append z x) Q) := by
    rw [←mapAppend]
    exact (MvPolynomial.map_eval ι.toRingHom (Fin.append z x) Q).symm
  have ku (x : Vec k n) : T.family.unit (extendVec ι.toRingHom (Fin.append z w)) (extendVec ι.toRingHom x)=
      ι (eval (Fin.append z x) T.unit) := by
    change eval (Fin.append (front _) _) _=_
    rw [fz,read]
  have value (x : Vec k n) : T.family.value (extendVec ι.toRingHom (Fin.append z w)) (extendVec ι.toRingHom x)=
      ι (eval (Fin.append z x) T.phase + dot w (fun i ↦ eval (Fin.append z x) (T.outputs i))) := by
    simp only [Twists.family,Twists.D,fz,bw,read,dot,extendVec,map_add,map_sum,map_mul]
    rfl
  unfold extensionSum
  apply Finset.sum_congr rfl
  intro x _
  change (if extendVec ι.toRingHom x∈T.domain (front (extendVec ι.toRingHom (Fin.append z w))) then
    (quadraticChar k (geometricValue ι (T.family.unit (extendVec ι.toRingHom (Fin.append z w))
      (extendVec ι.toRingHom x))):ℂ)*extendChar ψ (geometricValue ι
        (T.family.value (extendVec ι.toRingHom (Fin.append z w)) (extendVec ι.toRingHom x))) else 0)=_
  simp only [fz,ku,value,inv,char]
  rfl

/-- The unweighted trace on the original frequency grid. -/
theorem polynomialTwists_trace [Fintype k] (T : Twists k p n m) (unit : T.unit=1) (ψ : AddChar k ℂ)
    (z : Vec k p) (w : Vec k m) :
    extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)=
      phaseSum ψ {x | geomGrid (T.domain (extendVec (algebraMap k (Alg k)) z)) x}
        (fun x ↦ eval (Fin.append z x) T.phase + dot w (fun i ↦ eval (Fin.append z x) (T.outputs i))) := by
  rw [polynomialTwists_weightedTrace]
  simp only [unit,map_one,Int.cast_one,one_mul,phaseSum,Set.mem_ofPred_eq]

end DimensionGrowth
