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

/-! Descended endpoint deletion with the flag over the algebraic closure.
In the universal family the eight-by-four matrix varies, and the bounded
open is kept in the original eight coordinates. Its frozen matrix is the
section supplied by the actual geometric frame. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineRankOneQuadric
variable {k : Type} [Field k]

def basic (k : Type) [Field k] := normal (0 : Poly k 4) (isHomogeneous_zero ..)

def frameRead {K : Type} [Field K] (a : Vec K 32) (x : Vec K 4) : Vec K 8 :=
  fun i ↦ ∑ j,a (finProdFinEquiv (i,j))*x j

def maskParameters (E : Endpoint k 8 4 4) : Vec (Alg k) 32 :=
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) 4) (Vec (Alg k) 4))
  fun i ↦ L.toMatrix' ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm i).1 ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm i).2

theorem frameRead_parameters (E : Endpoint k 8 4 4) (x : Vec (Alg k) 4) :
    frameRead (maskParameters E) x=E.frame.symm (0,x) := by
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) 4) (Vec (Alg k) 4))
  rw [show E.frame.symm (0,x)=L x from rfl,←L.toMatrix'_mulVec x]
  funext i
  simp [maskParameters,frameRead,L,mulVec,dotProduct]

private def endpointPoly (k : Type) [Field k] (after : Bool) (i : Fin 8) : Poly k (40+6) :=
  ∑ j : Fin 4,X (((finProdFinEquiv (i,j)).castAdd 8).castAdd 6) *
    (X ((j.castAdd 2).natAdd 40) + if after then X (((j.castAdd 4).natAdd 32).castAdd 6) else 0)

private theorem endpointPoly_degree (k : Type) [Field k] (after : Bool) (i : Fin 8) :
    (endpointPoly k after i).totalDegree≤2 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  change 1+_≤1+1
  apply Nat.add_le_add_left
  apply (totalDegree_add ..).trans (max_le (totalDegree_X _).le ?_)
  cases after <;> simp

private theorem endpointPoly_eval {K : Type} [Field K] (after : Bool) (y : Vec K (40+6)) :
    topTwistChartMap (endpointPoly K after) y =
      frameRead (front (n:=8) (front (n:=6) y))
        (front (n:=2) (back (m:=40) y)+ if after then front (n:=4) (back (m:=32) (front (n:=6) y)) else 0) := by
  funext i
  cases after <;> simp [topTwistChartMap,endpointPoly,frameRead,front,back]

def frameTwists (k : Type) [Field k] (O : Set (Vec (Alg k) 8)) : Twists k 40 6 8 where
  domain z := {q∈twoEndpointFiber (basic (Alg k)) (front (n:=4) (back (m:=32) z)) (back (m:=4) (back (m:=32) z)) |
    frameRead (front (n:=8) z) (front (n:=2) q)∈O ∧
      frameRead (front (n:=8) z) (front (n:=2) q+front (n:=4) (back (m:=32) z))∈O}
  phase := 0
  outputs i := rename (Twists.dropCoefficients 32 8 6) (twoEndpointOutputPolynomials (basic k) i)

theorem frameTwists_output (O : Set (Vec (Alg k) 8)) (G : Poly (Alg k) 4) (hom : G.IsHomogeneous 3)
    (c : Vec (Alg k) 32) (z : Vec (Alg k) 8) (q : Vec (Alg k) 6) :
    (frameTwists k O).D (Fin.append c z) q=segreEndpointCoefficients (normal G hom) (front (n:=4) z) q := by
  have eq := twoEndpointOutputPolynomials_eval (algebraMap k (Alg k)) (basic k) z q
  change (fun i : Fin 8 ↦ eval (Fin.append (Fin.append c z) q) (geometric (rename (Twists.dropCoefficients 32 8 6) (twoEndpointOutputPolynomials (basic k) i))))=_
  simp only [geometric,map_rename,eval_rename,Twists.dropCoefficients_read]
  apply eq.trans
  unfold segreEndpointCoefficients
  apply congrArg (fun y : Vec (Alg k) 4 ↦ Fin.append (back (m:=4) (n:=2) q 1 • y) (front (m:=4) (n:=2) q))
  funext i
  congr 1
  fin_cases i <;> simp [basic,normal,forms]

theorem frameTwists_finite (O : Set (Vec (Alg k) 8)) : (frameTwists k O).finiteFibres := by
  let M := basic (Alg k)
  intro z w
  have decomp : Fin.append (m:=32) (n:=8) (front (m:=32) (n:=8) z) (back (m:=32) (n:=8) z)=z := Fin.append_castAdd_natAdd
  have read (q) := frameTwists_output O 0 (isHomogeneous_zero ..) (front (m:=32) (n:=8) z) (back (m:=32) (n:=8) z) q
  simp only [decomp] at read
  apply Set.Subsingleton.finite
  intro q h q' h'
  apply twoEndpointFiber_injOn M _ _ h.1.1 h'.1.1
  exact (splitEndpointCoordinates (Alg k) 4 4).symm.injective ((read q).symm.trans (h.2.trans (h'.2.symm.trans (read q'))))

set_option maxHeartbeats 550000 in
theorem frameTwists_size (a : ℕ) : ∃ b,∀ (k : Type) [Field k] (E : Endpoint k 8 4 4),
    complexity E.openSet a → (frameTwists k E.openSet).size b := by
  obtain ⟨b,col⟩ := twoEndpointFamily_complexity 4 4
  let c := 46+a+a*2
  let d := c+c+c*c
  obtain ⟨B,size⟩ := polynomialTwists_size 40 6 8 ((46+b)+d+(46+b)*d) 4
  refine ⟨B,?_⟩
  intro k _ E bound
  let K := Alg k
  let O := E.openSet
  let M := basic K
  let J := LinearMap.funLeft K K (Twists.dropCoefficients 32 8 6)
  let T := frameTwists k O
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
  have outputs := (twoEndpointPolynomial_degrees (basic k)).2
  apply size k T rfl (mask ▸ (complexity_linearPullback J (col K M)).inter ((cost false).inter (cost true)))
    (by simp [T,frameTwists]) (fun i ↦ (totalDegree_rename_le ..).trans (outputs i))
  intro σ z q
  have baseForm (i) : M.outputs i=geometric ((basic k).outputs i) := by fin_cases i <;> simp [M,basic,normal,forms,geometric]
  have inc := domain_stable (basic k) M baseForm σ (back (m:=32) z) q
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

end DimensionGrowth.SingleLineRankOneQuadric
