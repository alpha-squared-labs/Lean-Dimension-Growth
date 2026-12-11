/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeFrames
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Small regular slopes on the original cubic. Every point counted here
is taken in the twelve starting coordinates. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Starting from the actual binary quotient frame, all small regular
slopes together have the original projective estimate O_K(B^(39/4)).
The radial cubic `P t` and its divisibility test are over the ground
field, and use the same light coordinates throughout. -/
theorem nineBinary_originalSmallSlopes (pub : Claim.publishedCounting) (quad : Claim.quadrics)
    (K : Type) [Field K] [NumberField K] : ∃ C>(0:ℝ),∀ (F : Poly K 12) (G : Poly K 9)
      (L : Vec K 12 →ₗ[K] Vec K 9) (w : Vec ℝ 9) (σ : Equiv.Perm (Fin 9)),Function.Surjective L →
      (∀ x,eval x F=eval (L x) G) → G.IsHomogeneous 3 → effective G=9 → normalWeights G w →
      (∀ i : Fin 3,1/2<w (σ (Fin.natAdd 6 i))) → nineBinaryHeavyPartials G σ →
      ∃ P : Point K 2 → Poly K 5, (∀ t,(P t).IsHomogeneous 3) ∧
        (∀ t,∀ b : Basis (Fin 11) K (nineBinarySlopeSpace L σ t.rep),∃ E : Vec K 11 →ₗ[K] Vec K 6,
          Function.Surjective E ∧ (∀ x,nineBinaryLight σ (L (frameEmbedding b x))=E x 1 • t.rep) ∧
          linearPullback (frameEmbedding b) F=linearPullback E (binarySlopeForm 0 2 (P t))) ∧ ∀ B≥(2:ℝ),
      CardBound {q∈atHeight (hypersurface F) B | ∃ t : Point K 2,t.mulHeight≤2*B^(1/8:ℝ) ∧
        ¬X (0:Fin 5)^2∣P t ∧ nineBinaryLight σ (L q.rep)≠0 ∧ q.rep∈nineBinarySlopeSpace L σ t.rep}
        (C*B^(39/4:ℝ)) := by
  classical
  obtain ⟨c,pc,union⟩ := nineBinary_smallSlopeUnion pub quad K
  refine ⟨c,pc,?_⟩
  intro F G L w σ onto original hom rank weights high binary
  choose P hP form using (fun t : Point K 2 ↦ nineBinary_originalSlopeEquation L onto original hom rank weights σ
    high binary t.rep t.rep_ne_zero)
  refine ⟨P,hP,form,?_⟩
  intro B big
  let A := {t : Point K 2 | t.mulHeight≤2*B^(1/8:ℝ) ∧ ¬X (0:Fin 5)^2∣P t}
  let U (t : A) := nineBinarySlopeSpace L σ t.val.rep
  let b (t : A) := Module.finBasisOfFinrankEq K (U t) (nineBinarySlopeSpace_finrank L onto σ t.val.rep_ne_zero)
  choose E ontoE scal model using (fun t : A ↦ form t.val (b t))
  choose r R degree geo zeros using (fun t : A ↦ nineBinary_originalRegularResidual (b t) (E t)
    (ontoE t) (hP _) t.property.2 (model t))
  have count := union B big A (fun t ht ↦ ht.1) U b r R degree geo
  apply count.subset
  rintro q ⟨⟨on,height⟩,t,small,simple,nonzero,inside⟩
  let i : A := ⟨t,small,simple⟩
  let x := (b i).equivFun ⟨q.rep,inside⟩
  have lift : frameEmbedding (b i) x=q.rep := by simp [frameEmbedding,x]
  have openScalar : E i x 1≠0 := by
    intro z
    have id := scal i x
    rw [lift,z,zero_smul] at id
    exact nonzero id
  have zero := zeros i x openScalar (lift ▸ on)
  exact ⟨i,⟨inside,zero⟩,height⟩

end DimensionGrowth
