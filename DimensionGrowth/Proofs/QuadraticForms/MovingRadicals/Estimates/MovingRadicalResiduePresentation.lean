/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalGroundPencil
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalGoodGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection

/-! A bounded exceptional element supplies the ground-field moving
pencil and its split polynomial presentation in the original variables
of the count for pencils regular modulo the common radical, with all original vertex coordinates retained. -/

public noncomputable section
open Matrix Module MvPolynomial NumberField
open DimensionGrowth.MovingEightPair
namespace DimensionGrowth.MovingRadical

/-- Opening data of the moving-radical local estimate, including a maximal
direction on the original finite field and the minimum geometric rank. -/
@[expose] def residuePresentation {k : Type} [Field k] {n : ℕ}
    (N r f : ℕ) (G : Poly k n) : Prop :=
  ∃ (P : Pencil k N) (F : Poly k (N+2))
      (L : Vec k n →ₗ[k] Vec k (N+2)) (R : Vec k (N+2) →ₗ[k] Vec k n),
    finrank k P.commonRadical=f ∧
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) ∧
    (∀ y,L (R y)=y) ∧ G=linearPullback L F ∧
    (∃ t : Vec k 2,t≠0 ∧ (P.matrix t).rank=r) ∧
    (∀ t : Vec (Alg k) 2,t≠0 → 3≤(geometricMember P t).rank) ∧ ∀ t,(geometricMember P t).rank≤r

/-- The geometric specialization over any finite field of sufficiently
large characteristic gives an actual split ground-field quotient. -/
theorem originalPresentation {k : Type} [Field k] [Fintype k] {n N r f : ℕ}
    (wide : 7≤N) (four : 4≤r) (moving : r+f<N) (active : r=4 → 0<f) (char : N<ringChar k) {F : Poly k n}
    (geo : geoForm 3 F) (eff : effective F=N+2) (shape : geometricShape N r f (geometric F)) :
    residuePresentation N r f F := by
  obtain ⟨P,model,floor,stack,peak,upper⟩ := shape
  obtain ⟨G,L,J,split,eq,full,geoG⟩ := residueCubic_effectiveQuotient (by omega : 3<ringChar k) geo eff
  have onto : Function.Surjective L := fun v ↦ ⟨J v,split v⟩
  let D := geometricMap L
  have geom : geometric F=linearPullback D (geometric G) := eq ▸ linearPullback_baseChange _ L G
  have size : finrank (Alg k) (Vec (Alg k) N × Vec (Alg k) 2)=N+2 := by simp [finrank_prod]
  have frame : P.hasModel (geometric G) := (presents_effectiveQuotient_iff size D (geometricQuotient_surjective L onto)
    (fun x ↦ geom ▸ eval_linearPullback D x (geometric G)) ((effective_baseChange G).trans full) _).mp model
  obtain ⟨Q,E,values,dim,peakQ,minQ,maxQ⟩ := groundPencil wide four moving active char geoG.1 full P frame floor stack peak upper
  let A := (splitEndpointCoordinates k N 2).trans E
  let collect := A.symm.toLinearMap.comp L
  let sectionMap := J.comp A.toLinearMap
  have backMap (z) : collect (sectionMap z)=z :=
    (congrArg A.symm (split (A z))).trans (A.symm_apply_apply z)
  have compose : A.toLinearMap.comp collect=L := LinearMap.ext fun x ↦ A.apply_symm_apply (L x)
  refine ⟨Q,linearPullback A.toLinearMap G,collect,sectionMap,dim,?_,backMap,?_,peakQ,minQ,maxQ⟩
  · intro x t
    rw [eval_linearPullback]
    have coord : splitEndpointCoordinates k N 2 (Fin.append x t)=(x,t) :=
      (splitEndpointCoordinates k N 2).apply_symm_apply (x,t)
    exact (congrArg (fun w ↦ eval (E w) G) coord).trans (values x t)
  · rw [←linearPullback_comp_apply,compose,eq]


/-- A single bounded-norm element chosen from the original integral
coefficients works for all good finite residue fields. -/
theorem residuePresentationCertificate (K : Type) [Field K] [NumberField K] (n N : ℕ) (wide : 7≤N) :
    ∃ d : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → pencilCase g N (fun P ↦ ¬P.regularModRadical) →
      ∃ (r f : ℕ) (z : 𝓞 K),4≤r ∧ r+f<N ∧ f≤3 ∧
        (f=0 → 5≤r ∧ N+8≤3*r) ∧ (0<f → N+2≤3*r) ∧ z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^d ∧
        ∀ (k : Type) [Field k] [Fintype k] (ρ : 𝓞 K →+* k),N<ringChar k → ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=N+2 ∧ residuePresentation N r f G := by
  obtain ⟨d,certificate⟩ := movingGeometricCertificate N wide K n
  refine ⟨d,?_⟩
  intro F T big width g geo branch
  obtain ⟨r,f,z,four,moving,small,empty,active,nz,sz,good⟩ := certificate F T big width geo branch
  refine ⟨r,f,z,four,moving,small,empty,active,nz,sz,?_⟩
  intro k _ _ ρ char valid G
  obtain ⟨geom,rank,shape⟩ := good k ρ valid
  exact ⟨geom,rank,originalPresentation wide four moving (fun eq ↦ by by_contra! h; have := (empty (by omega)).1; omega) char geom rank shape⟩

end DimensionGrowth.MovingRadical
