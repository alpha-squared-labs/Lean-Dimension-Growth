/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantFrameTests
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantModelFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization

/-! Quantitative good reduction for the three geometric matrix models
of the determinant and hyperplane-section counts. No matrix frame or trace normal is required to descend
to the number field or to its residue field. -/

public noncomputable section
open MvPolynomial Matrix NumberField
open scoped Classical
namespace DimensionGrowth

private theorem coefficientTests {R k l : Type} [CommRing R] [Field k] [Field l]
    {n : ℕ} (P : Poly R n) (φ : R →+* k) (ψ : R →+* l)
    (same : ∀ a ∈ P.support.image P.coeff, φ a = 0 ↔ ψ a = 0) :
    map φ P = 0 → map ψ P = 0 := by
  intro zero
  ext d
  rw [coeff_map]
  change ψ (P.coeff d) = 0
  by_cases hd : d ∈ P.support
  · apply (same _ (Finset.mem_image_of_mem _ hd)).mp
    rw [← coeff_map, zero]
    simp
  · rw [notMem_support_iff.mp hd,map_zero]

/-- For a fixed normal rank, the section condition transfers under a
finite list of coefficient tests. It includes rank zero (the full
determinant) and also treats a positive-dimensional vertex. -/
theorem determinantSection_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) (r : ℕ) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ a ∈ H, φ a = 0 ↔ ψ a = 0) →
      determinantSection (map φ F) r → determinantSection (map ψ F) r := by
  let I := (Fin 3 × Fin 3) ⊕ (Fin 9 × Fin n)
  let e := Fintype.equivFin I
  let p := Fintype.card I
  let N : Mat (Poly R p) 3 := Matrix.of fun i j ↦ X (e (Sum.inl (i,j)))
  let A : Matrix (Fin 9) (Fin n) (Poly R p) := Matrix.of fun i j ↦ X (e (Sum.inr (i,j)))
  let T := determinantTraceEquation N A
  let D := (determinantCoordinateForms A).det - map C F
  let m := if r=0 then 9 else 8
  obtain ⟨H,normal⟩ := determinantFrame_rankTests N r
  obtain ⟨J,rank⟩ := determinantFrame_rankTests A m
  let S := (H ∪ J) ∪ (T.support.image T.coeff ∪ D.support.image D.coeff)
  obtain ⟨U,keep⟩ := polynomialFrame_specialization S
  refine ⟨U,?_⟩
  intro k l _ _ _ _ φ ψ same model
  obtain ⟨N₀,A₀,nr,ar,tr,det⟩ := (determinantSection_iff_coordinateFrame _ _).mp model
  let data : I → k := Sum.elim (fun z ↦ N₀ z.1 z.2) (fun z ↦ A₀ z.1 z.2)
  let x := data ∘ e.symm
  let α := eval₂Hom φ x
  have first : N.map α=N₀ := by ext i j; simp [N,α,x,data]
  have second : A.map α=A₀ := by ext i j; simp [A,α,x,data]
  obtain ⟨y,test⟩ := keep k l φ ψ same x
  let β := eval₂Hom ψ y
  have agrees (a) (ha : a ∈ S) : α a=0 ↔ β a=0 := test a ha
  have traceEq (E : Type) [Field E] (ρ : R →+* E) (z : Vec E p) :
      map (eval₂Hom ρ z) T = determinantTraceEquation (N.map (eval₂Hom ρ z)) (A.map (eval₂Hom ρ z)) :=
    determinantTraceEquation_map ..
  have detEq (E : Type) [Field E] (ρ : R →+* E) (z : Vec E p) :
      map (eval₂Hom ρ z) D = (determinantCoordinateForms (A.map (eval₂Hom ρ z))).det - map ρ F := by
    have base : (eval₂Hom ρ z).comp C = ρ := RingHom.ext fun _ ↦ eval₂_C ..
    rw [show D=_ from rfl,map_sub,RingHom.map_det,RingHom.mapMatrix_apply,
      determinantCoordinateForms_map,MvPolynomial.map_map,base]
  have vanishT : map α T=0 := by simpa only [α,traceEq,←first,←second] using tr
  have vanishD : map α D=0 := by
    rw [show α=eval₂Hom φ x from rfl,detEq,show A.map (eval₂Hom φ x)=A₀ from second,det,sub_self]
  have t' := coefficientTests T α β (fun a h ↦ agrees a (Finset.mem_union_right _
    (Finset.mem_union_left _ (by simpa only [Finset.mem_image] using h)))) vanishT
  have d' := coefficientTests D α β (fun a h ↦ agrees a (Finset.mem_union_right _
    (Finset.mem_union_right _ (by simpa only [Finset.mem_image] using h)))) vanishD
  apply (determinantSection_iff_coordinateFrame _ _).mpr
  refine ⟨N.map β,A.map β,?_,?_,(traceEq l ψ y).symm.trans t', sub_eq_zero.mp ((detEq l ψ y).symm.trans d')⟩
  · exact (normal k l α β (fun a h ↦ agrees a (Finset.mem_union_left _ (Finset.mem_union_left _ h)))).mp (first ▸ nr)
  · exact (rank k l α β (fun a h ↦ agrees a (Finset.mem_union_left _ (Finset.mem_union_right _ h)))).mp (second ▸ ar)

/-- A single algebraic integer, of norm bounded by a fixed power of the
coefficient width, preserves the actual cubic, its effective dimension,
geometric integrality and its geometric matrix model at every prime
avoiding it. The specified normal rank may be zero. -/
theorem determinantSection_reductionCertificate (K : Type) [Field K] [NumberField K] (n r : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → determinantSection (geometric f) r →
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G = effective f ∧ determinantSection (geometric G) r := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  obtain ⟨U,models⟩ := determinantSection_reductionTests P r
  obtain ⟨V,ranks⟩ := effectiveRank_reductionTests P
  obtain ⟨W,factors⟩ := affineIrreducibility_tests P 3 (by decide)
  let H := (U ∪ V) ∪ W
  obtain ⟨D,certificate⟩ := tests_normProduct K H
  refine ⟨D,?_⟩
  intro F T big hom width f geo model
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
  have image := models (Alg K) (Alg k) (g.comp θ) (h.comp θ)
    (fun a ha ↦ same _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha)))
  rw [original,reduced] at image
  exact ⟨⟨hom.map ρ,(irreducible ((geo.1.map _).totalDegree geo.2.ne_zero) geo.2).2⟩,
    (effective_baseChange (E:=Alg k) G).symm.trans (eqRank.symm.trans (effective_baseChange (E:=Alg K) f)),
    image model⟩

end DimensionGrowth
