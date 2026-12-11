/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds

/-! Bounded polynomial Fourier families on a moving open with a
nonvanishing, variable determinant character. -/
public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- A single complexity bound for the domain, value graph and unit
graph of a polynomial twist family. The mask may depend on the original
parameter z and is independent of its dual frequency w. -/
theorem signedPolynomialTwists_size (p n m b d : ℕ) :
    ∃ B, ∀ (k : Type) [Field k] (T : Twists k p n m), T.unit.totalDegree≤d →
      complexity (joint T.domain) b → T.phase.totalDegree≤d → (∀ i,(T.outputs i).totalDegree≤d) →
      (∀ (σ : Alg k ≃ₐ[k] Alg k) z x, extendVec σ.toRingHom x∈T.domain (extendVec σ.toRingHom z) ↔ x∈T.domain z) →
      (∀ z x, x∈T.domain z → eval (Fin.append z x) (geometric T.unit)≠0) → T.size B := by
  let N := (p+m)+n
  let U := N+b
  obtain ⟨a,graphs⟩ := polynomialGraph_complexity N U (1+d)
  let B := max (max U a) (1+d)
  refine ⟨B,?_⟩
  intro k _ T unit mask deg out stable nonzero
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
  let V := linearPullback L (geometric T.unit)
  have uval (y : Vec K N) : T.family.unit (front (n:=n) y) (back (m:=p+m) y)=eval y V := by
    rw [show eval y V=eval (L y) (geometric T.unit) from eval_linearPullback ..,take]; rfl
  have leU : U≤B := (le_max_left U a).trans (le_max_left ..)
  have lea : a≤B := (le_max_right U a).trans (le_max_left ..)
  have led : d≤B := (Nat.le_add_left _ _).trans (le_max_right ..)
  refine ⟨deg.trans led,fun i ↦ (out i).trans led,unit.trans led,?_,?_⟩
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
    exact ⟨domain.enlarge leU,(graphs K W R domain dr).enlarge lea,(graphs K W V domain ((pullDegree _ unit).trans (by omega))).enlarge lea,
      polynomialRegOn W R,polynomialRegOn W V,fun y hy ↦ nonzero _ _ (show y∈joint T.family.domain from eqW.symm ▸ hy)⟩
  · intro σ z x
    have pv (Q : Poly k (p+n)) :
        eval (Fin.append (front (n:=m) (extendVec σ.toRingHom z)) (extendVec σ.toRingHom x)) (geometric Q)=
        σ (eval (Fin.append (front z) x) (geometric Q)) := by
      rw [←show extendVec σ.toRingHom (Fin.append (front (n:=m) z) x)=
          Fin.append (front (n:=m) (extendVec σ.toRingHom z)) (extendVec σ.toRingHom x) from mapAppend ..]
      exact eval_geometric_conjugate σ _ _
    refine ⟨stable σ (front z) x,fun _ ↦ ⟨?_,pv T.unit⟩⟩
    simp only [Twists.family,Twists.D,pv,dot,map_add,map_sum,map_mul]
    rfl

end DimensionGrowth
