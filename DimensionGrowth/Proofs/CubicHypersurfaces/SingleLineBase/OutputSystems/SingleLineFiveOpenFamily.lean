/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteUniversalTwists
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport
import all DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricTwistParameters
import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPolynomialImageGrid

/-! The geometric normal section varies as a nine-by-four matrix. Both
endpoint tests use the same open in the original nine variables. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SingleLineFive
open QuaternaryFiniteTwists (family)
variable {k : Type} [Field k]

abbrev arity := QuaternaryFiniteTwists.Parameters 5
abbrev baseCount := 36+arity

def frameRead {R : Type} [CommRing R] (a : Vec R 36) (x : Vec R 4) : Vec R 9 :=
  fun i ↦ ∑ j,a (finProdFinEquiv (i,j))*x j

def sectionParameters (E : Endpoint k 9 5 4) : Vec (Alg k) 36 :=
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) 5) (Vec (Alg k) 4))
  let e : Fin 9 × Fin 4 ≃ Fin 36 := finProdFinEquiv
  fun i ↦ L.toMatrix' (e.symm i).1 (e.symm i).2

theorem frameRead_section (E : Endpoint k 9 5 4) (x : Vec (Alg k) 4) :
    frameRead (sectionParameters E) x=E.frame.symm (0,x) := by
  let L := E.frame.symm.toLinearMap.comp (LinearMap.inr (Alg k) (Vec (Alg k) 5) (Vec (Alg k) 4))
  rw [show E.frame.symm (0,x)=L x from rfl,←L.toMatrix'_mulVec x]
  funext i
  simp [sectionParameters,frameRead,L,mulVec,dotProduct]

def maskPoint {R : Type} [CommRing R] (s : Bool) (y : Vec R baseCount) (x : Vec R 6) : Vec R 9 :=
  frameRead (front (n:=arity) y) (front (m:=4) (n:=2) x+
    if s then front (n:=5) (back (m:=80) (back (m:=36) y)) else 0)

def masked (k : Type) [Field k] (O : Set (Vec (Alg k) 9)) : Twists k baseCount 6 9 where
  domain y := {x∈(family k 5).domain (back (m:=36) y) | maskPoint false y x∈O ∧ maskPoint true y x∈O}
  phase := 0
  outputs i := rename (Twists.dropCoefficients 36 arity 6) ((family k 5).outputs i)

theorem masked_outputs (O : Set (Vec (Alg k) 9)) (y : Vec (Alg k) baseCount) (x : Vec (Alg k) 6) :
    (masked k O).D y x=(family k 5).D (back (m:=36) y) x := by
  obtain ⟨⟨a,z⟩,rfl⟩ := (Fin.appendEquiv (α:=Alg k) 36 arity).surjective y
  change (masked k O).D (Fin.append a z) x=(family k 5).D (back (Fin.append a z)) x
  rw [show back (Fin.append a z)=z from funext (Fin.append_right a z)]
  funext i
  simp only [Twists.D,masked,geometric,map_rename,eval_rename,Twists.dropCoefficients_read]

theorem masked_finite (O : Set (Vec (Alg k) 9)) : (masked k O).finiteFibres := by
  intro z w
  apply (QuaternaryFiniteTwists.finiteFibres k 5 (back (m:=36) z) w).subset
  exact fun x h ↦ ⟨h.1.1,(masked_outputs O z x).symm.trans h.2⟩

private def maskPoly (K : Type) [Field K] (s : Bool) : Fin 9 → Poly K (baseCount+6) := fun i ↦
  ∑ j : Fin 4,X (((finProdFinEquiv (i,j) : Fin 36).castAdd arity).castAdd 6) *
    (X ((j.castAdd 2).natAdd baseCount)+if s then X ((((j.castAdd 5).natAdd 80).natAdd 36).castAdd 6) else 0)

private theorem maskPoly_degree (K : Type) [Field K] (s : Bool) (i : Fin 9) : (maskPoly K s i).totalDegree≤2 := by
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X]
  change 1+_≤1+1
  apply Nat.add_le_add_left
  apply (totalDegree_add ..).trans (max_le (totalDegree_X _).le ?_)
  cases s <;> simp

private theorem maskPoly_read (K : Type) [Field K] (s : Bool) (u : Vec K (baseCount+6)) :
    topTwistChartMap (maskPoly K s) u=maskPoint s (front (n:=6) u) (back (m:=baseCount) u) := by
  funext i
  cases s <;> simp [topTwistChartMap,maskPoly,maskPoint,frameRead,front,back]

/-- Uniform complexity with no descent condition on either geometric
matrix. The open in the original space descends over the residue field. -/
theorem masked_size (a : ℕ) : ∃ b,∀ (k : Type) [Field k] (E : Endpoint k 9 5 4),
    complexity E.openSet a → (masked k E.openSet).size b := by
  obtain ⟨d,old⟩ := QuaternaryFiniteTwists.family_size 5
  let s := baseCount+6
  let c := s+a+a*2
  let m := c+c+c*c
  let r := s+d
  obtain ⟨b,fmt⟩ := polynomialTwists_size baseCount 6 9 (r+m+r*m) d
  refine ⟨b,?_⟩
  intro k _ E cx
  let K := Alg k
  let T := family k 5
  let J : Vec K s →ₗ[K] Vec K ((arity+9)+6) := LinearMap.pi
    (Fin.addCases (Fin.addCases (fun i ↦ LinearMap.proj ((i.natAdd 36).castAdd 6)) (fun _ ↦ 0))
      (fun i ↦ LinearMap.proj (i.natAdd baseCount)))
  have read (u : Vec K s) : J u=Fin.append (Fin.append (back (m:=36) (front (n:=6) u)) (0 : Vec K 9)) (back (m:=baseCount) u) := by
    funext i
    cases i using Fin.addCases with
    | left j => cases j using Fin.addCases <;> simp [J,front,back,-Fin.natAdd_eq_addNat]
    | right j => simp [J,back]
  have setEq : joint (masked k E.openSet).domain=J ⁻¹' joint T.family.domain ∩
      (topTwistChartMap (maskPoly K false) ⁻¹' E.openSet ∩ topTwistChartMap (maskPoly K true) ⁻¹' E.openSet) := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_preimage,maskPoly_read,read,joint,Twists.family,
      Set.mem_ofPred_eq,Fin.append_left,Fin.append_right]
    change (_ ∧ _ ∧ _) ↔ (back u∈T.domain (front (n:=9) (Fin.append (back (m:=36) (front (n:=6) u)) (0:Vec K 9))) ∧ _ ∧ _)
    rw [show front (n:=9) (Fin.append (back (m:=36) (front (n:=6) u)) (0:Vec K 9))=back (m:=36) (front (n:=6) u) from funext (Fin.append_left _ _)]
    rfl
  have sz := old k
  apply fmt k _ rfl
  · rw [setEq]
    exact (complexity_linearPullback J sz.2.2.2.1.1).inter
      ((topTwistChart_preimageComplexity _ (maskPoly_degree K false) cx).inter
        (topTwistChart_preimageComplexity _ (maskPoly_degree K true) cx))
  · simp [masked]
  · exact fun i ↦ (totalDegree_rename_le ..).trans (sz.2.1 i)
  · intro σ z x
    let g := σ.toRingHom
    let y := back (m:=36) z
    have desc := (sz.2.2.2.2 σ (Fin.append y (0:Vec K 9)) x).1
    have h : front (n:=9) (extendVec g (Fin.append y (0:Vec K 9)))=extendVec g y :=
      funext fun i ↦ congrArg σ (Fin.append_left ..)
    change extendVec g x∈T.domain (front (extendVec g (Fin.append y (0:Vec K 9)))) ↔ x∈T.domain (front (Fin.append y 0)) at desc
    rw [h,show front (n:=9) (Fin.append y (0:Vec K 9))=y from funext (Fin.append_left y (0:Vec K 9))] at desc
    have mk (s : Bool) : maskPoint s (extendVec g z) (extendVec g x)=extendVec g (maskPoint s z x) := by
      funext i
      cases s <;> simp [maskPoint,frameRead,extendVec,front,back,g,map_sum]
    exact and_congr desc (and_congr ((mk false) ▸ E.descent σ _) ((mk true) ▸ E.descent σ _))

end DimensionGrowth.SingleLineFive
