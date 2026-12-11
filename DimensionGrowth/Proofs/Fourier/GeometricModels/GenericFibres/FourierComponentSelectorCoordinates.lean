/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointSelectorCoordinates
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierJointEquationDegrees

/-! One actual parameter component and the ambient joint polynomials
deciding the canonical selector on all its geometric fibres. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial Topology
namespace DimensionGrowth.Fourier
open EndpointOrthogonality BettiPhaseGraph Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 90000
set_option maxHeartbeats 600000

variable {b : ℕ} (p n : ℕ) (s : IntegralPatternFormat b)
local notation "B₀" => IntegralPatternRing (p+n) b s
local notation "R₀" => Poly (B₀) p
local notation "W" => relativeIntegralPatternLocus p n s
abbrev componentSelectorFibreMap {A R : Type} [CommRing A] [CommRing R] (n : ℕ) (φ : A →+* R) :
    Spec (.of (Poly R n)) ⟶ Spec (.of (Poly A n)) := Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))
local notation "sp" φ:arg => componentSelectorFibreMap n φ

/-- The component ring carries one relative tree. Each of its opens is
decided by a subset of the same bounded joint polynomials over the given
field. Each point of the principal cut recovers its exact geometric tree. -/
theorem integralPattern_componentSelector (depth : ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] (θ : (B₀) →+* K) (Q : PrimeSpectrum (Poly K p)),
      ∃ (D : Poly K p) (rows : Finset (Poly K (p+n))) (T : OpenClosedCut (Spec (.of (Poly (Poly K p ⧸ Q.asIdeal) n)))),
        D ∉ Q.asIdeal ∧ D.totalDegree ≤ N ∧ rows.card ≤ N ∧ (∀ t ∈ rows,t.totalDegree ≤ N) ∧
        (∀ O ∈ T.opens, ∃ h ⊆ rows, ∀ x : PrimeSpectrum (Poly (Poly K p ⧸ Q.asIdeal) n),
          x ∉ O ↔ ∀ t ∈ h, MvPolynomial.map (Ideal.Quotient.mk Q.asIdeal) (jointAsFibre K p n t) ∈ x.asIdeal) ∧
        ∀ (z : Vec K p) (ρ : (Poly K p ⧸ Q.asIdeal) →+* K), ρ.comp (Ideal.Quotient.mk Q.asIdeal) = eval z →
          eval z D ≠ 0 → T.pull (sp ρ) =
            canonicalSupportCut K {x | Fin.append z x ∈ integralPatternFibre s θ} depth := by
  classical
  let flatten := fibreAsJoint (B₀) p n
  obtain ⟨N,choose⟩ := canonicalSupportCut_uniformTests (W) (relativeIntegralPatternLocus_constructible p n s)
    depth MvPolynomial.totalDegree (fun t ↦ (flatten t).totalDegree)
  refine ⟨N,fun K _ _ θ Q ↦ ?_⟩
  let L := Poly K p ⧸ Q.asIdeal
  let β := MvPolynomial.map (σ := Fin p) θ
  let qK := Ideal.Quotient.mk Q.asIdeal
  let γ := qK.comp β
  let η := (algebraMap L (FractionRing L)).comp γ
  obtain ⟨I,prime,g,rows,kill,nz,bg,card,weight,cuts,special⟩ := choose _ η
  have ker (t : (R₀)) : η t = 0 ↔ γ t = 0 :=
    map_eq_zero_iff _ (IsFractionRing.injective L (FractionRing L))
  let q := Ideal.Quotient.mk I
  let δ := Ideal.Quotient.lift I γ (fun t ht ↦ (ker t).mp (kill ht))
  have fac : δ.comp q = γ := Ideal.Quotient.lift_comp_mk ..
  let T := schemeSupportCut ((sp q) ⁻¹' (W)) depth
  let row (t : Poly (R₀) n) := MvPolynomial.map θ (flatten t)
  have eqRow (t : Poly (R₀) n) :
      MvPolynomial.map δ (MvPolynomial.map q t) = MvPolynomial.map qK (jointAsFibre K p n (row t)) := by
    rw [show jointAsFibre K p n (row t) = MvPolynomial.map β t from
      (jointAsFibre_map θ (flatten t)).symm.trans (congrArg (MvPolynomial.map β)
        (DFunLike.congr_fun (jointAsFibre_fibreAsJoint (B₀) p n) t))]
    rw [map_map,map_map,fac]
  refine ⟨β g,rows.image row,T.pull (sp δ),fun bad ↦ nz ((ker g).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr bad)),
    (Finset.sup_mono (support_map_subset θ g)).trans bg,Finset.card_image_le.trans card,?_,?_,?_⟩
  · rintro t ht
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.sup_mono (support_map_subset θ (flatten v))).trans (weight v hv)
  · intro O ho
    rw [OpenClosedCut.opens_pull] at ho
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨h,sub,decides⟩ := cuts U hU
    refine ⟨h.image row,Finset.image_subset_image sub,fun x ↦ ?_⟩
    change (sp δ) x ∉ U ↔ _
    rw [decides]
    simp only [Finset.forall_mem_image]
    exact forall_congr' fun t ↦ forall_congr' fun _ ↦
      (show MvPolynomial.map δ (MvPolynomial.map q t) ∈ x.asIdeal ↔ _ by rw [eqRow])
  · intro z ρ coord nonzero
    let τ := ρ.comp δ
    have τq : τ.comp q = (eval z).comp β := by
      rw [show τ.comp q = ρ.comp (δ.comp q) from rfl,fac]
      exact congrArg (fun f : Poly K p →+* K ↦ f.comp β) coord
    have compose {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) :
        (sp b) ≫ (sp a) = sp (b.comp a) := by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (MvPolynomial.map_map a b)))
    rw [OpenClosedCut.pull_comp,compose]
    apply special K τ (by change (τ.comp q) g ≠ 0; rw [τq]; exact nonzero)
    intro x
    change (((sp τ) ≫ (sp q)) (CurveMarkedIdeal.parameterPoint (aeval x)) ∈ (W)) ↔ _
    rw [compose,τq]
    exact relativeIntegralPatternLocus_point p n s θ z x

end DimensionGrowth.Fourier
