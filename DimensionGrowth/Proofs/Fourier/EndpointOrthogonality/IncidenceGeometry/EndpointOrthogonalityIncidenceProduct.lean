/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalityMaskedIncidenceCharts

/-! Relative product of the Artin–Schreier torsor with the entire free
affine space on the closed coefficient incidence. -/

@[expose] public noncomputable section
namespace DimensionGrowth.ArtinSchreierTwist
open MvPolynomial
variable (k : Type) [Field k] [Fintype k] {A : Type} [CommRing A] (f : ℕ) (r : A)

omit [Field k] in
/-- Pullback of the residual Artin–Schreier cover to all free variables.
The comparison is over the full free affine bundle and preserves its root. -/
theorem endpointIncidence_affineProduct :
    let c := (C : A →+* Poly A f)
    ∃ e : Cover k (c r) ≃+* Poly (Cover k r) f,
      (∀ p : Poly A f,e (AdjoinRoot.of (equation k (c r)) p)=map (AdjoinRoot.of (equation k r)) p) ∧
      e (generator k (c r))=C (generator k r) := by
  intro c
  let B := Cover k r
  let R := Cover k (c r)
  let i := AdjoinRoot.of (equation k r)
  let j := AdjoinRoot.of (equation k (c r))
  let u := generator k r
  let v := generator k (c r)
  let P : Poly A f →+* Poly B f := map i
  have rel : Polynomial.eval₂ P (C u) (equation k (c r))=0 := by
    simp only [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_add,Polynomial.eval₂_C]
    rw [show P (c r)=C (i r) from map_C ..]
    rw [←map_pow,←map_add,←map_sub]
    have eq := generator_equation k r
    change u^Fintype.card k-u=i r at eq
    rw [show u^Fintype.card k-(u+i r)=0 by linear_combination eq,map_zero]
  let toPoly := AdjoinRoot.lift P (C u) rel
  have base (a) : toPoly (j a)=P a := AdjoinRoot.lift_of rel
  have root : toPoly v=C u := AdjoinRoot.lift_root rel
  have eqn : Polynomial.map c (equation k r)=equation k (c r) := by simp [equation]
  let inc := AdjoinRoot.map c (equation k r) (equation k (c r)) (eqn ▸ dvd_refl _)
  have inc_i (a) : inc (i a)=j (c a) := AdjoinRoot.map_of c _ _ _ a
  have inc_u : inc u=v := AdjoinRoot.map_root c _ _ _
  let fromPoly := eval₂Hom inc (fun h : Fin f ↦ j (X h))
  have backC (a : B) : fromPoly (C a)=inc a := eval₂Hom_C _ _ _
  have backX (h : Fin f) : fromPoly (X h)=j (X h) := eval₂Hom_X' _ _ _
  have left : fromPoly.comp toPoly=RingHom.id R := by
    apply AdjoinRoot.ringHom_ext
    · apply MvPolynomial.ringHom_ext
      · intro a
        change fromPoly (toPoly (j (c a)))=j (c a)
        rw [base,show P (c a)=C (i a) from map_C ..,backC,inc_i]
      · intro h
        change fromPoly (toPoly (j (X h)))=j (X h)
        rw [base,show P (X h)=X h from map_X ..,backX]
    · change fromPoly (toPoly v)=v
      rw [root,backC,inc_u]
  have right : toPoly.comp fromPoly=RingHom.id (Poly B f) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      have coeff : toPoly.comp inc=(C : B →+* Poly B f) := by
        apply AdjoinRoot.ringHom_ext
        · apply RingHom.ext
          intro a
          change toPoly (inc (i a))=C (i a)
          rw [inc_i,base]
          exact map_C ..
        · change toPoly (inc u)=C u
          rw [inc_u,root]
      change toPoly (fromPoly (C b))=C b
      rw [backC]
      exact DFunLike.congr_fun coeff b
    · intro h
      change toPoly (fromPoly (X h))=X h
      rw [backX,base]
      exact map_X ..
  exact ⟨RingEquiv.ofRingHom toPoly fromPoly right left,base,root⟩

/-- Under the closed-stratum product, a deck translation acts on the
residual factor only and fixes every free coordinate. -/
theorem endpointIncidence_affineProductDeck [Algebra k A]
    (e : Cover k (C r : Poly A f) ≃+* Poly (Cover k r) f)
    (base : ∀ p : Poly A f,e (AdjoinRoot.of (equation k (C r)) p)=map (AdjoinRoot.of (equation k r)) p)
    (root : e (generator k (C r))=C (generator k r)) (s : k) :
    e.toRingHom.comp (deck k (C r) s).val=(map (deck k r s).val).comp e.toRingHom := by
  let i := AdjoinRoot.of (equation k r)
  let j := AdjoinRoot.of (equation k (C r : Poly A f))
  have coeff : (deck k r s).val.comp i=i := (deck k r s).property
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro p
    have fixed : (deck k (C r) s).val (j p)=j p := DFunLike.congr_fun (deck k (C r) s).property p
    change e ((deck k (C r) s).val (j p))=map (deck k r s).val (e (j p))
    rw [fixed,base,MvPolynomial.map_map]
    exact (congrArg (fun u ↦ map u p) coeff).symm
  · change e ((deck k (C r) s).val (generator k (C r)))=map (deck k r s).val (e (generator k (C r)))
    rw [root,deck_generator,map_add,root,map_C,deck_generator,map_add]
    apply congrArg (_+·)
    change e (j (C (algebraMap k A s)))=C (i (algebraMap k A s))
    rw [base,map_C]

end DimensionGrowth.ArtinSchreierTwist
