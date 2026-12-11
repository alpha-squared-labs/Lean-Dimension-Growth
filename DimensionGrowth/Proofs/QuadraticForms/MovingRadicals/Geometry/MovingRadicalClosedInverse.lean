/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalInverseTrace
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilStationaryTwists
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! Closed compatibility equations on the signed normal inverse graph.
The two inverse coordinates still have a unique value above each
retained normal point, including after geometric specialization. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] {p c : ℕ}

@[expose] def closedNormalTwists (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4))
    (H : Fin c → Poly k (p+4)) : Twists k p 4 2 :=
  {normalInverseTwists L D M V with
    domain z := {x | x∈(normalInverseTwists L D M V).domain z ∧ ∀ i,eval (Fin.append z x) (geometric (H i))=0}}

private theorem geomDegree {n : ℕ} (Q : Poly k n) : (geometric Q).totalDegree=Q.totalDegree := by
  simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]

private theorem closedDomain (p c d : ℕ) : ∃ b,∀ (k : Type) [Field k] (L : Poly k p) (D : Poly k 2)
    (M V : Poly k (p+4)) (H : Fin c → Poly k (p+4)),L.totalDegree≤d → D.totalDegree≤d → M.totalDegree≤d →
    (∀ i,(H i).totalDegree≤d) → complexity (joint (closedNormalTwists L D M V H).domain) b := by
  obtain ⟨a,base⟩ := normalInverseTwists_domain p d
  let h := (p+4)+(c+d)+1
  refine ⟨a+h+a*h,?_⟩
  intro k _ L D M V H dL dD dM dH
  let C : Chart (Alg k) (p+4) := ⟨List.ofFn (fun i ↦ geometric (H i)),[]⟩
  have bounds : C.bounded (c+d) := by
    constructor
    · simp [C]
    · intro Q mem
      obtain ⟨i,rfl⟩ : ∃ i,geometric (H i)=Q := by simpa [C] using mem
      rw [geomDegree];exact (dH i).trans (by omega)
  have eq : joint (closedNormalTwists L D M V H).domain=joint (normalInverseTwists L D M V).domain ∩ C.carrier := by
    ext z
    simp only [joint,closedNormalTwists,Set.mem_ofPred_eq,Set.mem_inter_iff,Fin.append_castAdd_natAdd]
    simp [Chart.carrier,C]
  exact eq ▸ (base k L D M V dL dD dM).inter (Chart.complexity_carrier bounds)

theorem closedNormalTwists_size (p c d : ℕ) : ∃ b,∀ (k : Type) [Field k] (L : Poly k p) (D : Poly k 2)
    (M V : Poly k (p+4)) (H : Fin c → Poly k (p+4)),L.totalDegree≤d → D.totalDegree≤d → M.totalDegree≤d →
    V.totalDegree≤d → (∀ i,(H i).totalDegree≤d) → (closedNormalTwists L D M V H).size b := by
  obtain ⟨a,domain⟩ := closedDomain p c d
  obtain ⟨b,size⟩ := signedPolynomialTwists_size p 4 2 a (d+1)
  refine ⟨b,?_⟩
  intro k _ L D M V H dL dD dM dV dH
  apply size k _ ((totalDegree_rename_le ..).trans (dD.trans (by omega))) (domain k L D M V H dL dD dM dH) (dV.trans (by omega))
  · intro i;exact (totalDegree_X _).le.trans (by omega)
  · intro σ z x
    have exti (i) : extendVec σ.toRingHom x i=σ (x i) := rfl
    simp only [closedNormalTwists,normalInverseTwists,Set.mem_ofPred_eq,←mapAppend,
      show front (m:=2) (n:=2) (extendVec σ.toRingHom x)=extendVec σ.toRingHom (front (m:=2) (n:=2) x) from rfl,
      eval_geometric_conjugate,exti,←map_mul,map_eq_one_iff _ σ.injective,map_ne_zero_iff _ σ.injective,map_eq_zero_iff _ σ.injective]
  · rintro z x ⟨⟨_,eq,_⟩,_⟩
    have nz : eval (front (m:=2) (n:=2) x) (geometric D)≠0 := fun s ↦ by simp [s] at eq
    simp only [closedNormalTwists,normalInverseTwists,geometric,MvPolynomial.map_rename,eval_rename,Function.comp_def,Fin.append_right]
    exact nz

theorem closedNormalTwists_finite (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4)) (H : Fin c → Poly k (p+4)) :
    (closedNormalTwists L D M V H).finiteFibres := by
  intro z w
  exact (normalInverseTwists_finite L D M V z w).subset (fun _ h ↦ ⟨h.1.1,h.2⟩)

theorem closedNormalTwists_curve (L : Poly k p) (D : Poly k 2) (M V : Poly k (p+4)) (H : Fin c → Poly k (p+4))
    (z : Vec (Alg k) p) (P : Poly (Alg k) 2) (np : P≠0)
    (cut : ∀ x∈(closedNormalTwists L D M V H).domain z,eval (front (m:=2) (n:=2) x) P=0) :
    dimAtMost ((closedNormalTwists L D M V H).domain z) 1 := by
  let T := closedNormalTwists L D M V H
  let d := max (max L.totalDegree D.totalDegree) (max M.totalDegree (univ.sup (fun i ↦ (H i).totalDegree)))
  obtain ⟨b,cx⟩ := closedDomain p c d
  have mask := cx k L D M V H ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))
    ((le_max_left ..).trans (le_max_right ..)) (fun i ↦ (le_sup (f:=fun i ↦ (H i).totalDegree) (mem_univ i)).trans ((le_max_right ..).trans (le_max_right ..)))
  have fibre : T.domain z={x | Fin.append z x∈joint T.domain} := by ext x;simp [joint]
  apply incidence_dimension_over_head (m:=2) (n:=2) (a:=1) (d:=0) (T.domain z) (fibre ▸ mask.fibre z) {t | eval t P=0}
    (hypersurface_dimAtMost np) cut
  intro t
  apply dimAtMost_zero_of_finite
  apply Set.Subsingleton.finite
  rintro u ⟨⟨lu,du,_⟩,_⟩ v ⟨⟨lv,dv,_⟩,_⟩
  have hf (w : Vec (Alg k) 2) : front (m:=2) (n:=2) (Fin.append t w)=t := funext (Fin.append_left t w)
  rw [hf] at du dv
  exact inverseTail_unique lu du lv dv

end DimensionGrowth.MovingRadical
