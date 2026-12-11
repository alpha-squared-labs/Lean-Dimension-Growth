/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalGeometricSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelSpecialization

/-! One exceptional element, bounded using the original integral cubic
alone, preserves the dimensions of the regular pencil modulo its common
radical and its rank bounds throughout the geometric residue pencil. -/

public noncomputable section
open Matrix MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth.RegularRadical

theorem geometricCertificate (N : ℕ) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      effective f=N+2 →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          (geoForm 3 f → geoForm 3 G) ∧ effective G=N+2 ∧
          ∀ m≤N, geometricModel N m (geometric f) → geometricModel N m (geometric G) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  choose U₀ models using fun m : Fin (N+1) ↦ geometricModel_tests N m.val P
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
  intro m hm old
  let r : Fin (N+1) := ⟨m,by omega⟩
  have image := models r (Alg K) (Alg k) (g.comp θ) (h.comp θ) (fun a ha ↦ same _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,ha⟩))))
  rw [original,reduced] at image
  exact image old


/-- Start from the positive radical in the count for pencils regular modulo the common radical.
The same nonsingular quotient dimension works over all good geometric residue fields. -/
theorem positiveGeometricCertificate (N : ℕ) (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T →
      (∀ d,integralWidth (F.coeff d:K) T) → let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → pencilCase f N Pencil.positiveRegularKernel →
      ∃ (m : ℕ) (z : 𝓞 K),4≤m ∧ m<N ∧ N≤m+3 ∧ z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 → let G := map ρ F
          geoForm 3 G ∧ effective G=N+2 ∧ geometricModel N m (geometric G) := by
  obtain ⟨D,cert⟩ := geometricCertificate N K n
  refine ⟨D,?_⟩
  intro F T big width f geo shape
  obtain ⟨P,eff,model,floor,_,lo,hi,t,nt,_,four,sum⟩ := shape
  let m := (P.matrix t).rank
  have mk : m+finrank (Alg K) P.commonRadical=N := sum
  have stack : (stacked P.M₀ P.M₁).rank=m := Nat.add_right_cancel ((stacked_rank_add_radical P).trans mk.symm)
  obtain ⟨z,nz,sz,good⟩ := cert F T big (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1) width eff
  refine ⟨m,z,four,by omega,by omega,nz,sz,?_⟩
  intro k _ ρ live G
  obtain ⟨geom,rank,keep⟩ := good k ρ live
  exact ⟨geom geo,rank,keep m (by omega) ⟨P,model,floor,stack,t,nt,rfl⟩⟩

end DimensionGrowth.RegularRadical
