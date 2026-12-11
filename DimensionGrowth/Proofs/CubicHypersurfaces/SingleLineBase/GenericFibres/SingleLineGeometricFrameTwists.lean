/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneFourierLayers
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPairOpenTrace
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMaskParameters
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankOneMaskParameters

/-! The endpoint family with four quadratic outputs over the residue field.
The splitting frame and the residual cubic are allowed over its algebraic closure.
The open set is read in the original eight coordinates through a varying matrix. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineOrdinaryRuling
open SingleLineRankOneQuadric (frameRead maskParameters frameRead_parameters endpointPoly endpointPoly_eval endpointPoly_degree)
variable {k : Type} [Field k]

def frameTwists (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4) (O : Set (Vec (Alg k) 8)) : Twists k 40 6 8 where
  domain z := {q∈twoEndpointFiber M (front (n:=4) (back (m:=32) z)) (back (m:=4) (back (m:=32) z)) |
    frameRead (front (n:=8) z) (front (n:=2) q)∈O ∧
      frameRead (front (n:=8) z) (front (n:=2) q+front (n:=4) (back (m:=32) z))∈O}
  phase := 0
  outputs i := rename (Twists.dropCoefficients 32 8 6) (twoEndpointOutputPolynomials N i)

theorem frameTwists_output (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4)
    (over : ∀ i, M.outputs i=geometric (N.outputs i)) (O : Set (Vec (Alg k) 8))
    (c : Vec (Alg k) 32) (z : Vec (Alg k) 8) (q : Vec (Alg k) 6) :
    (frameTwists N M O).D (Fin.append c z) q=segreEndpointCoefficients M (front (n:=4) z) q := by
  have eq := twoEndpointOutputPolynomials_eval (algebraMap k (Alg k)) N z q
  change (fun i : Fin 8 ↦ eval (Fin.append (Fin.append c z) q) (geometric (rename (Twists.dropCoefficients 32 8 6) (twoEndpointOutputPolynomials N i))))=_
  simp only [geometric,map_rename,eval_rename,Twists.dropCoefficients_read]
  apply eq.trans
  unfold segreEndpointCoefficients
  apply congrArg (fun y : Vec (Alg k) 4 ↦ Fin.append (back (m:=4) (n:=2) q 1 • y) (front (m:=4) (n:=2) q))
  funext i
  exact congrArg (eval (front (n:=2) q+front (n:=4) z)) (over i).symm

theorem frameTwists_finite (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4)
    (over : ∀ i,M.outputs i=geometric (N.outputs i)) (O : Set (Vec (Alg k) 8)) :
    (frameTwists N M O).finiteFibres := by
  intro z w
  have decomp : Fin.append (m:=32) (n:=8) (front (m:=32) (n:=8) z) (back (m:=32) (n:=8) z)=z := Fin.append_castAdd_natAdd
  have read (q) := frameTwists_output N M over O (front (m:=32) (n:=8) z) (back (m:=32) (n:=8) z) q
  simp only [decomp] at read
  apply Set.Subsingleton.finite
  intro q h q' h'
  apply twoEndpointFiber_injOn M _ _ h.1.1 h'.1.1
  exact (splitEndpointCoordinates (Alg k) 4 4).symm.injective ((read q).symm.trans (h.2.trans (h'.2.symm.trans (read q'))))

set_option maxHeartbeats 550000 in
theorem frameTwists_size (a : ℕ) : ∃ b,∀ (k : Type) [Field k] (E : Endpoint k 8 4 4),
    ∀ (N : NormalForms k 4 4) (M : NormalForms (Alg k) 4 4), (∀ i,M.outputs i=geometric (N.outputs i)) →
      complexity E.openSet a → (frameTwists N M E.openSet).size b := by
  obtain ⟨b,col⟩ := twoEndpointFamily_complexity 4 4
  let c := 46+a+a*2
  let d := c+c+c*c
  obtain ⟨B,size⟩ := polynomialTwists_size 40 6 8 ((46+b)+d+(46+b)*d) 4
  refine ⟨B,?_⟩
  intro k _ E N M over bound
  let K := Alg k
  let O := E.openSet
  let J := LinearMap.funLeft K K (Twists.dropCoefficients 32 8 6)
  let T := frameTwists N M O
  have read (y : Vec K 46) : J y=Fin.append (back (m:=32) (front (n:=6) y)) (back (m:=40) y) := by
    funext i
    cases i using Fin.addCases <;> simp [J,Twists.dropCoefficients,front,back,-Fin.natAdd_eq_addNat]
  have mask : joint T.domain=J ⁻¹' twoEndpointFamily M ∩
      (topTwistChartMap (endpointPoly K false) ⁻¹' O ∩ topTwistChartMap (endpointPoly K true) ⁻¹' O) := by
    ext y
    change _ ↔ J y∈twoEndpointFamily M ∧ _ ∧ _
    simp only [Set.mem_preimage]
    rw [read,endpointPoly_eval,endpointPoly_eval]
    let z := back (m:=32) (n:=8) (front (m:=40) (n:=6) y)
    let q := back (m:=40) (n:=6) y
    have f : front (m:=8) (n:=6) (Fin.append z q)=z := funext (Fin.append_left z q)
    have g : back (m:=8) (n:=6) (Fin.append z q)=q := funext (Fin.append_right z q)
    change _ ↔ (back (m:=8) (n:=6) (Fin.append z q)∈twoEndpointFiber M
      (front (n:=4) (front (m:=8) (n:=6) (Fin.append z q))) (back (m:=4) (front (m:=8) (n:=6) (Fin.append z q)))) ∧ _ ∧ _
    simp only [f,g,Bool.false_eq_true,ite_false,ite_true,add_zero]
    rfl
  have cost (s : Bool) : complexity (topTwistChartMap (endpointPoly K s) ⁻¹' O) c :=
    topTwistChart_preimageComplexity _ (endpointPoly_degree K s) bound
  have outputs := (twoEndpointPolynomial_degrees N).2
  apply size k T rfl (mask ▸ (complexity_linearPullback J (col K M)).inter ((cost false).inter (cost true)))
    (by simp [T,frameTwists]) (fun i ↦ (totalDegree_rename_le ..).trans (outputs i))
  intro σ z q
  have inc := domain_stable N M over σ (back (m:=32) z) q
  have comm (u : Vec K 32) (v : Vec K 4) : frameRead (extendVec σ.toRingHom u) (extendVec σ.toRingHom v)=
      extendVec σ.toRingHom (frameRead u v) := by funext i;simp [frameRead,extendVec,map_sum,map_mul]
  let c : Vec K 32 := front (m:=32) (n:=8) z
  let x : Vec K 4 := front (m:=4) (n:=2) q
  let y : Vec K 4 := front (m:=4) (n:=4) (back (m:=32) (n:=8) z)
  let f {d : ℕ} (u : Vec K d) := extendVec σ.toRingHom u
  have equiv (v : Vec K 4) : frameRead (f c) (f v)∈O ↔ frameRead c v∈O := by
    rw [show frameRead (f c) (f v)=f (frameRead c v) from comm c v]
    exact E.descent σ _
  change (_ ∧ frameRead (f c) (f x)∈O ∧ frameRead (f c) (f x+f y)∈O) ↔
    (_ ∧ frameRead c x∈O ∧ frameRead c (x+y)∈O)
  have add : f x+f y=f (x+y) := funext fun i ↦ (σ.map_add ..).symm
  rw [add]
  exact and_congr inc (and_congr (equiv x) (equiv (x+y)))

end DimensionGrowth.SingleLineOrdinaryRuling
