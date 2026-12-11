/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencyCoordinates
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Normal-frequency support intersected with a base stratum in the
displacement and tangent frequency. Both costs add on each scalar slice. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {K : Type} [Field K] {N : ℕ}

@[expose] def normalLayerBase (Y : Set (Vec K ((N+2)+N))) : Set (Vec K ((N+2)+(N+2))) :=
  {z | Fin.append (front z) (front (n:=2) (back z))∈Y}

@[expose] def normalLayer (Y : Set (Vec K ((N+2)+N))) (E : Set (Vec K ((2+((N+2)+N))+2)))
    (z : Vec K ((N+2)+(N+2))) : Set (Vec K 2) := {a | z∈normalLayerBase Y ∧ a∈normalScalarFibre E z}

theorem normalLayer_support (N b c : ℕ) : ∃ B C : ℕ,∀ (K : Type) [Field K] [IsAlgClosed K]
    (Y : Set (Vec K ((N+2)+N))) (E : Set (Vec K ((2+((N+2)+N))+2))),
    complexity Y c → complexity E b → ∀ (j₀ j : ℕ),j₀≤(N+2)+N → j≤2 → codimAtLeast Y j₀ →
    (∀ u,codimAtLeast {l | Fin.append u l∈E} j) →
    complexity (normalLayerBase Y) C ∧ codimAtLeast (normalLayerBase Y) j₀ ∧
      complexity (joint (normalLayer Y E)) B ∧ ∀ a,codimAtLeast {z | a∈normalLayer Y E z} (j₀+j) := by
  let n := N+2
  let s := n+N
  let C := n+n+c
  let L := (n+n)+2+C
  let D := (n+n)+2+b
  refine ⟨L+D+L*D,C,?_⟩
  intro K _ _ Y E cy ce j₀ j cap₀ cap cody freqs
  let base := assocBlocks (K:=K) n N 2
  let cut := (leftBlock s 2).comp base
  have read (z) : cut z=Fin.append (front z) (front (m:=N) (n:=2) (back z)) := by
    change front (n:=2) (assocBlocks n N 2 z)=_
    rw [assoc_apply,left_append]
  have ontoHead : Function.Surjective (leftBlock (K:=K) s 2) := fun y ↦ ⟨Fin.append y 0,left_append ..⟩
  have onto : Function.Surjective cut := ontoHead.comp (assoc_onto n N 2)
  have head : normalLayerBase Y=cut ⁻¹' Y := by ext z;change _ ↔ cut z∈Y;rw [read];rfl
  have baseCx : complexity (normalLayerBase Y) C := head ▸ complexity_linearPullback cut cy
  have jointCx := (normalScalarFibre_support cap E ce freqs).1
  let all := leftBlock (K:=K) (n+n) 2
  have eq : joint (normalLayer Y E)=all ⁻¹' (normalLayerBase Y) ∩ DimensionGrowth.joint (normalScalarFibre E) := by rfl
  refine ⟨baseCx,head ▸ codimAtLeast_surjectivePreimage cut onto cody,eq ▸ (complexity_linearPullback all baseCx).inter jointCx,?_⟩
  intro a
  let reg := assocBlocks (K:=K) 2 s 2
  let X := (leftBlock (K:=K) s 2 ⁻¹' Y) ∩ {y : Vec K (s+2) | reg (Fin.append a y)∈E}
  have x₀ := complexity_linearPullback (leftBlock (K:=K) s 2) cy
  have x₁ := (complexity_linearPullback reg ce).fibre a
  have dy : dimAtMost Y ((s-j₀:ℕ):ℤ) := by
    rcases cody with empty|⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ dim
  have dim := incidence_dimension_over_head (m:=s) (n:=2) (a:=s-j₀) (d:=2-j) X (x₀.inter x₁) Y dy
    (fun _ h ↦ h.1) (fun y ↦ by
      refine dimAtMost_subset (T:={l | Fin.append (Fin.append a y) l∈E}) ?_ ?_
      · intro l hx
        have one : reg (Fin.append a (Fin.append y l))∈E := hx.2
        change Fin.append (Fin.append a y) l∈E
        simpa only [reg,assoc_apply,left_append,right_append] using one
      · rcases freqs (Fin.append a y) with empty|⟨_,dim⟩
        · exact Or.inl empty
        · exact dimAtMost_of_affineDim_le _ dim)
  have same : {z | a∈normalLayer Y E z}=base ⁻¹' X := by
    ext z
    change (Fin.append (front z) (front (n:=2) (back z))∈Y ∧ _∈E) ↔
      (front (n:=2) (base z)∈Y ∧ reg (Fin.append a (base z))∈E)
    simp only [reg,base,assoc_apply,left_append,right_append]
  have fixed : codimAtLeast X (j₀+j) := Or.inr ⟨by dsimp [s,n] at *;omega,by
    rw [show s+2-(j₀+j)=(s-j₀)+(2-j) by dsimp [s,n] at *;omega]
    exact affineDim_le_of_dimAtMost dim⟩
  exact same ▸ codimAtLeast_surjectivePreimage base (assoc_onto n N 2) fixed

theorem normalLayerBase_grid {k : Type} [Field k] (Y : Set (Vec (Alg k) ((N+2)+N))) (z : Vec k ((N+2)+(N+2))) :
    geomGrid (normalLayerBase Y) z ↔ geomGrid Y (Fin.append (front z) (front (n:=2) (back z))) := by
  let ι := algebraMap k (Alg k)
  have pack {p s} (u : Vec k p) (v : Vec k s) :
      extendVec ι (Fin.append u v)=Fin.append (extendVec ι u) (extendVec ι v) := by
    funext i;cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change _ ↔ extendVec ι (Fin.append _ _)∈Y
  rw [pack];rfl

end DimensionGrowth.MovingRadical
