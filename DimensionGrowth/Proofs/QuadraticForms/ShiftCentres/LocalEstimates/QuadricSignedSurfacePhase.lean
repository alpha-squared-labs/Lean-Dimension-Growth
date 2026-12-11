/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.SignedPolynomialFamilyTwists
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.GeometricPolynomialCompactModule
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! The inverse-coordinate graph of a ternary level with two endpoint
deletions, an arbitrary polynomial additive phase and the Kummer unit y. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

def quadricSignedLevelTwists (Q : Poly k 3) (P : Poly k 4) (u d : k) : Twists k 0 4 0 where
  domain _ := {x | eval (front (m:=3) (n:=1) x) (geometric Q)=0 ∧ x 0*x 3=1 ∧
    x 0+algebraMap k (Alg k) u≠0 ∧ x 0+algebraMap k (Alg k) d≠0}
  phase := P
  outputs := Fin.elim0
  unit := X 0

theorem quadricSignedLevelTwists_size (D : ℕ) : ∃ b,∀ (k : Type) [Field k] (Q : Poly k 3) (P : Poly k 4) (u d : k),
    Q.totalDegree≤2 → P.totalDegree≤D → (quadricSignedLevelTwists Q P u d).size b := by
  obtain ⟨B,size⟩ := signedPolynomialTwists_size 0 4 0 (4+4+1) (D+1)
  refine ⟨B,?_⟩
  intro k _ Q P u d qdeg pdeg
  let T := quadricSignedLevelTwists Q P u d
  let K := Alg k
  let ι := algebraMap k K
  let q : Poly K 4 := rename (Fin.castAdd 1) (geometric Q)
  let I : Chart K 4 := ⟨[q,X 0*X 3-1],[X 0+C (ι u),X 0+C (ι d)]⟩
  have qd : q.totalDegree≤4 := (totalDegree_rename_le ..).trans
    (by simpa only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using qdeg.trans (by decide : 2≤4))
  have line (a : k) : ((X 0+C (ι a) : Poly K 4)).totalDegree≤4 := (totalDegree_add ..).trans (by simp)
  have inv : ((X 0*X 3-1 : Poly K 4)).totalDegree≤4 := (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by simp)) (by simp))
  have mask : complexity I.carrier (4+4+1) := Chart.complexity_carrier
    (b:=4) (by simp [I,Chart.bounded,qd,inv,line])
  have chart (x : Vec K 4) : x∈I.carrier ↔ x∈T.domain 0 := by
    simp [I,Chart.carrier,T,quadricSignedLevelTwists,q,eval_rename,sub_eq_zero,ι,and_assoc]
    rfl
  have same : joint T.domain=I.carrier := by
    ext x
    change back (m:=0) (n:=4) x∈T.domain 0 ↔ x∈I.carrier
    rw [←chart]
    have zero : back (m:=0) (n:=4) x=x := by funext i;change x _=x _;apply congrArg x;apply Fin.ext;simp
    rw [zero]
  apply size k T ((totalDegree_X _).le.trans (by omega)) (same ▸ mask) (pdeg.trans (by omega)) (fun i ↦ i.elim0)
  · intro σ z x
    have head : front (m:=3) (n:=1) (extendVec σ.toRingHom x)=extendVec σ.toRingHom (front (m:=3) (n:=1) x) := rfl
    have atX (i) : extendVec σ.toRingHom x i=σ (x i) := rfl
    have add (c : k) : σ (x 0)+algebraMap k (Alg k) c=σ (x 0+algebraMap k (Alg k) c) := by rw [map_add,σ.commutes]
    simp only [T,quadricSignedLevelTwists,Set.mem_ofPred_eq,head,eval_geometric_conjugate,atX,←map_mul,add,
      map_eq_one_iff _ σ.injective,map_eq_zero_iff _ σ.injective,map_ne_zero_iff _ σ.injective]
  · rintro z x ⟨_,inverse,_,_⟩
    have nz : x 0≠0 := fun h ↦ by simp [h] at inverse
    change eval (Fin.append z x) (geometric (X 0 : Poly k (0+4)))≠0
    rw [geometric,map_X,eval_X]
    exact (Fin.append_right z x (0:Fin 4)).symm ▸ nz

theorem quadricSignedLevelTwists_dimension (Q : Poly k 3) (P : Poly k 4) (u d : k) (deg : Q.totalDegree≤2)
    (nz : Q≠0) : dimAtMost ((quadricSignedLevelTwists Q P u d).domain 0) 2 := by
  let T := quadricSignedLevelTwists Q P u d
  obtain ⟨b,sz⟩ := quadricSignedLevelTwists_size P.totalDegree
  have size := sz k Q P u d deg le_rfl
  have cx := Phase.nullaryDomain_complexity size.2.2.2.1
  have nz' : geometric Q≠0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k (Alg k)).injective)).mpr nz
  have hypo := hypersurface_dimAtMost nz'
  apply incidence_dimension_over_head (m:=3) (n:=1) (a:=2) (d:=0) (T.domain 0) cx _ hypo (fun _ mem ↦ mem.1)
  intro x
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  intro t ht s hs
  have val (a : Vec (Alg k) 1) (ha : Fin.append x a∈T.domain 0) : x 0*a 0=1 := by
    have eq := ha.2.1
    simpa only [show (0:Fin 4)=(0:Fin 3).castAdd 1 from rfl,show (3:Fin 4)=(0:Fin 1).natAdd 3 from rfl,Fin.append_left,Fin.append_right] using eq
  have nonzero : x 0≠0 := fun h ↦ by simpa [h] using val t ht
  have eq := mul_left_cancel₀ nonzero ((val t ht).trans (val s hs).symm)
  funext i
  simpa only [Subsingleton.elim i 0] using eq

end DimensionGrowth
