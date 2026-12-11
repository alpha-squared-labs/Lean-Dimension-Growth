/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernarySmallSpan
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreTopSupportGeometry
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointInjection

/-! The degree-three and degree-four geometric supports on the
two-dimensional five-quadric endpoint fibres. The Fourier input is
explicit; the two joint codimension estimates are sixteen-variable
statements in the original (p,v,c,ℓ) coordinates. -/

@[expose] public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

/-- One extra frequency condition in degree three adds to the three
base conditions, giving a joint codimension-four locus. -/
theorem fiveTernary_degreeThree_jointCodim {b : ℕ} (M : NormalForms k 3 5)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (grade : ∀ y,(E y).Nonempty → affineDim (twoEndpointFiber M (front (n:=5) y) (back (m:=3) y))=2)
    (extra : ∀ y,(E y).Nonempty → codimAtLeast (E y) 1) : codimAtLeast (joint E) 4 := by
  let A := {y : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front y) (back y))}
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=12) ?_⟩
  apply incidence_dimension_over_head (a:=5) (d:=7) (joint E) cx A
    (segreDim_of_codim (fiveTernary_twoEndpoint_codimension M (NeZero.ne _))) (fun z hz ↦ (grade _ ⟨back (m:=8) z,hz⟩).ge)
  intro y
  have eq : {w | Fin.append y w∈joint E}=E y := by
    ext w;change back (Fin.append y w)∈E (front (Fin.append y w)) ↔ _
    rw [show back (Fin.append y w)=w from funext (Fin.append_right y w),show front (Fin.append y w)=y from funext (Fin.append_left y w)]
  rw [eq]
  rcases (E y).eq_empty_or_nonempty with empty|non
  · exact Or.inl empty
  · exact segreDim_of_codim (extra y non)

/-- In degree four the three plus three conditions on the general
stratum and the four plus two conditions on its complement both give
codimension six in the sixteen original parameters. -/
theorem fiveTernary_degreeFour_jointCodim {b : ℕ} (M : NormalForms k 3 5)
    (E : Vec k 8 → Set (Vec k 8)) (cx : complexity (joint E) b)
    (grade : ∀ y,(E y).Nonempty → affineDim (twoEndpointFiber M (front (n:=5) y) (back (m:=3) y))=2)
    (ordinary : ∀ y,(E y).Nonempty → codimAtLeast (E y) 2)
    (extra : ∀ y,(E y).Nonempty → y∉fiveTernarySmallSpan M → codimAtLeast (E y) 3) :
    codimAtLeast (joint E) 6 := by
  let W := joint E
  let B := largeFibreLocus (m:=8) (n:=8) W 5
  have read (y : Vec k 8) : y∈B ↔ ¬dimAtMost (E y) (5:ℕ) := by
    have eq : {w | Fin.append y w∈W}=E y := by
      ext w;change back (Fin.append y w)∈E (front (Fin.append y w)) ↔ _
      rw [show back (Fin.append y w)=w from funext (Fin.append_right y w),show front (Fin.append y w)=y from funext (Fin.append_left y w)]
    change (¬dimAtMost _ (5:ℕ)) ↔ _
    rw [eq]
  obtain ⟨c,bc⟩ := largeFibreLocus_complexity 8 8 b 5
  obtain ⟨_,cc⟩ := constructibleComplement_bound 8 c
  have sizeB : complexity B c := bc k W cx
  let A := {y : Vec k (3+5) | 2≤affineDim (twoEndpointFiber M (front y) (back y))}
  have small : dimAtMost (W∩(front (n:=8) ⁻¹' Bᶜ)) 10 :=
    segreJointCut (a:=5) (d:=5) E cx Bᶜ A (cc k B sizeB) (segreDim_of_codim (fiveTernary_twoEndpoint_codimension M (NeZero.ne _)))
      (fun y hy _ ↦ (grade y hy).ge) (fun y _ no ↦ by_contra fun h ↦ no ((read y).mpr h))
  have big : dimAtMost (W∩(front (n:=8) ⁻¹' B)) 10 := by
    apply segreJointCut (a:=4) (d:=6) E cx B (fiveTernarySmallSpan M) sizeB
      (segreDim_of_codim (fiveTernary_smallSpan_codimension M)) _ (fun y hy _ ↦ segreDim_of_codim (ordinary y hy))
    intro y hy hit
    by_contra no
    exact (read y).mp hit (segreDim_of_codim (extra y hy no))
  refine Or.inr ⟨by decide,affineDim_le_of_dimAtMost (d:=10) (dimAtMost_subset ?_ (dimAtMost_union small big))⟩
  intro z hz
  by_cases h : front (n:=8) z∈B
  · exact Or.inr ⟨hz,h⟩
  · exact Or.inl ⟨hz,h⟩

/-- Coefficient-frequency support of a fixed cohomological degree on
the actual dimension-two stratum of the original endpoint family. -/
def fiveTernaryDoubleDegreeSupport {l : Type} [Field l] [Fintype l] (A : EtaleData)
    (T : Twists l (3+5) (3+2) (5+3)) (ψ : AddChar l ℂ) (i : ℕ)
    (z : Vec (Alg l) (3+5)) : Set (Vec (Alg l) (5+3)) :=
  {w | affineDim (T.domain z)=(2:ℕ) ∧ A.rank T.family ψ (Fin.append z w) i≠0}

set_option maxHeartbeats 500000 in
/-- From the stated Fourier-support comparison, the two-dimensional
part of `Claim.ternaryQuadricsOrRankOneSection` has bounded-complexity degree-three and degree-four loci
of codimensions four and six in the original parameter space. -/
theorem fiveTernary_doubleDegreeSupports (A : EtaleData) (fourier : Claim.fourierSupport A) :
    ∃ B b p₀ : ℕ, ∀ (l : Type) [Field l] [Fintype l] [NeZero (2:l)], p₀<ringChar l →
      ∀ (H : NormalForms l 3 5) (M : NormalForms (Alg l) 3 5),
        (∀ j,M.outputs j=geometric (H.outputs j)) → ∀ (ψ : AddChar l ℂ), ψ≠1 →
      ∃ T : Twists l (3+5) (3+2) (5+3), T.size B ∧ T.finiteFibres ∧ T.unit=1 ∧
      (∀ z,T.domain z=twoEndpointFiber M (front z) (back z)) ∧
      (∀ z x,T.D z x=fiveTernaryEndpointOutput M (front z) x) ∧
      (∀ z w,extensionSum T.family (Algebra.ofId l (Alg l)) ψ (Fin.append z w)=twoEndpointTrace H M ψ z w) ∧
      let V := fiveTernaryDoubleDegreeSupport A T ψ
      complexity (joint (V 3)) b ∧ codimAtLeast (joint (V 3)) 4 ∧
        complexity (joint (V 4)) b ∧ codimAtLeast (joint (V 4)) 6 := by
  obtain ⟨B,input⟩ := endpointTwists_inputs twoEndpointGeometry 3 5
  obtain ⟨b,p₀,use⟩ := fourier B
  refine ⟨B,b,p₀,?_⟩
  intro l _ _ _ high H M defn ψ nt
  let ι := algebraMap l (Alg l)
  let : NeZero (2:Alg l) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:l))⟩
  let T := endpointTwists H M
  let V := fiveTernaryDoubleDegreeSupport A T ψ
  obtain ⟨size,finite⟩ := input l H M defn
  have applySupport (i : ℕ) := use l high _ _ _ T ψ nt size (fun _ ↦ rfl) finite 2 i
  have grade (i) (z) (h : (V i z).Nonempty) : affineDim (twoEndpointFiber M (front (n:=5) z) (back (m:=3) z))=2 := h.choose_spec.1
  have stalk (i z) (d : affineDim (twoEndpointFiber M (front z) (back z))=2) :
      V i z={w | A.rank T.family ψ (Fin.append z w) i≠0} := by
    ext w; exact and_iff_right d
  have read (z) (x) : T.D z x=fiveTernaryEndpointOutput M (front z) x := by
    exact (twist_output_value ι H M z x).trans (congrArg (fun v ↦ Fin.append (back x 1 • v) (front x))
      (funext fun i ↦ congrArg (eval _) (defn i).symm))
  refine ⟨T,size,finite,rfl,fun _ ↦ rfl,read,endpointTwists_trace H M ψ,?_⟩
  refine ⟨(applySupport 3).1,fiveTernary_degreeThree_jointCodim M (V 3) (applySupport 3).1 (grade 3) ?_,
    (applySupport 4).1,fiveTernary_degreeFour_jointCodim M (V 4) (applySupport 4).1 (grade 4) ?_ ?_⟩
  · intro z h
    rw [stalk 3 z (grade 3 z h)]
    exact ((applySupport 3).2 z (grade 3 z h)).1
  · intro z h
    rw [stalk 4 z (grade 4 z h)]
    exact ((applySupport 4).2 z (grade 4 z h)).1
  · intro z h good
    rw [stalk 4 z (grade 4 z h)]
    apply ((applySupport 4).2 z (grade 4 z h)).2 rfl 3
    intro C top
    change 3≤finrank (Alg l) (outputDirections (T.D z) C)
    have point : topComponent (twoEndpointFiber M (front (n:=5) z) (back (m:=3) z)) C 2 := top
    have lower : 3≤finrank (Alg l) (outputDirections (fiveTernaryEndpointOutput M (front (n:=5) z)) C) := by
      apply Nat.le_of_not_gt
      intro low
      apply good
      exact ⟨grade 4 z h,C,point,low⟩
    exact lower.trans_eq (congrArg (fun f : Vec (Alg l) (3+2) → Vec (Alg l) (5+3) ↦
      finrank (Alg l) (outputDirections f C)) (funext (read z)).symm)

end DimensionGrowth
