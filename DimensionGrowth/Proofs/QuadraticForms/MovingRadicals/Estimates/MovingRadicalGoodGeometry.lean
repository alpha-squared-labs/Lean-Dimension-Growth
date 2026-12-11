/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalGeometricShape
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalDimensions
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! One exceptional element, bounded using the original integral cubic
alone, preserves the dimensions of the moving pencil and its common
radical and its rank bounds throughout the geometric residue pencil. -/

public noncomputable section
open Matrix MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth.MovingRadical
open RegularRadical

theorem geometricCertificate (N : ℕ) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      effective f=N+2 →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          (geoForm 3 f → geoForm 3 G) ∧ effective G=N+2 ∧
          ∀ r≤N, ∀ a≤N, geometricShape N r a (geometric f) → geometricShape N r a (geometric G) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  choose U₀ models using fun i : Fin (N+1) × Fin (N+1) ↦ geometricShape_tests N i.1.val i.2.val P
  let U := Finset.univ.biUnion U₀
  obtain ⟨V,ranks⟩ := effectiveRank_reductionTests P
  obtain ⟨W,factors⟩ := affineIrreducibility_tests P 3 (by decide)
  let H := (U ∪ V) ∪ W
  obtain ⟨D,certificate⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big hom width f full
  let t (i : Fin p) := F.coeff (e.symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have equation : map θ P=F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F hom.totalDegree_le
  obtain ⟨z,nz,sz,keep⟩ := certificate T t big (fun i ↦ width _)
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good G
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let h := (algebraMap k (Alg k)).comp ρ
  have original : map (g.comp θ) P = geometric f := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have reduced : map (h.comp θ) P = geometric G := by
    rw [←MvPolynomial.map_map,equation]; exact (MvPolynomial.map_map ..).symm
  have same (v) (hv : v ∈ H) : (g.comp θ) v=0 ↔ (h.comp θ) v=0 := by
    change g (θ v)=0 ↔ algebraMap k (Alg k) (ρ (θ v))=0
    have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
    rw [map_eq_zero_iff _ inj,map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact (keep (RingHom.ker ρ) good v hv).symm
  have irreducible := factors (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_right _ ha))
  rw [original,reduced] at irreducible
  have eqRank := ranks (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
  rw [original,reduced] at eqRank
  refine ⟨fun geo ↦ ⟨hom.map ρ,(irreducible ((geo.1.map _).totalDegree geo.2.ne_zero) geo.2).2⟩,
    (effective_baseChange (E:=Alg k) G).symm.trans (eqRank.symm.trans ((effective_baseChange (E:=Alg K) f).trans full)),
    ?_⟩
  intro r hr a ha old
  let i : Fin (N+1) × Fin (N+1) := (⟨r,by omega⟩,⟨a,by omega⟩)
  have image := models i (Alg K) (Alg k) (g.comp θ) (h.comp θ) (fun a ha ↦ same _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))))
  rw [original,reduced] at image
  exact image old


/-- One bounded exceptional element works for every good residue
characteristic, including pencils whose generic radical moves after the
common kernel is divided out. The same generic rank and common radical
dimension retain the two single-transform inequalities. -/
theorem movingGeometricCertificate (N : ℕ) (wide : 7≤N) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T →
      (∀ d,integralWidth (F.coeff d:K) T) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → pencilCase G N (fun P ↦ ¬P.regularModRadical) →
      ∃ (r f : ℕ) (z : 𝓞 K),4≤r ∧ r+f<N ∧ f≤3 ∧
        (f=0 → 5≤r ∧ N+8≤3*r) ∧ (0<f → N+2≤3*r) ∧
        z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 → let H := map ρ F
          geoForm 3 H ∧ effective H=N+2 ∧ geometricShape N r f (geometric H) := by
  obtain ⟨D,cert⟩ := geometricCertificate N K n
  refine ⟨D,?_⟩
  intro F T big width G geo branch
  obtain ⟨P,eff,model,minimum,moving⟩ := branch
  obtain ⟨p,maximum,four,three,empty,active⟩ :=
    P.movingRadical_singleTransformRanks ((effective_baseChange G).trans eff) model wide minimum moving
  let r := (P.matrix p).rank
  let f := finrank (Alg K) P.commonRadical
  have np : p≠0 := by
    rintro rfl
    simp [Pencil.matrix] at four
  have rk : r≤N := by simpa only [Fintype.card_fin] using (P.matrix p).rank_le_card_height
  have dim := stacked_rank_add_radical P
  change (stacked P.M₀ P.M₁).rank+f=N at dim
  have sum := (P.matrix p).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at sum
  have strict : P.commonRadical<(P.matrix p).mulVecLin.ker := lt_of_le_of_ne (iInf_le _ p) fun eq ↦
    moving ⟨p,np,fun x ↦ by
      change x∈(P.matrix p).mulVecLin.ker ↔ _
      rw [←eq,Pencil.commonRadical,Submodule.mem_iInf]
      rfl⟩
  have smaller := Submodule.finrank_lt_finrank_of_lt strict
  change r+finrank (Alg K) (P.matrix p).mulVecLin.ker=N at sum
  change f<finrank (Alg K) (P.matrix p).mulVecLin.ker at smaller
  obtain ⟨z,nz,sz,good⟩ := cert F T big (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) width eff
  refine ⟨r,f,z,four,(Nat.add_lt_add_left smaller r).trans_eq sum,three,empty,active,nz,sz,?_⟩
  intro k _ ρ valid H
  obtain ⟨geom,effH,shape⟩ := good k ρ valid
  exact ⟨geom geo,effH,shape r rk f (by omega) ⟨P,model,minimum,by omega,⟨p,np,rfl⟩,maximum⟩⟩

end DimensionGrowth.MovingRadical
