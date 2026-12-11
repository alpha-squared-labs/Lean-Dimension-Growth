/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.ResidueBoxes

/-! A single integer certificate preserves the effective rank of the cubic
and the smoothness of its chosen coordinate section. -/

public noncomputable section
open MvPolynomial Module NumberField
open scoped Classical
namespace DimensionGrowth

private def zeroSection {R : Type} [CommRing R] {m s : ℕ} : Poly R (m+s) →+* Poly R m :=
  eval₂Hom C (Fin.append X (fun _ ↦ 0))

private theorem zeroSection_map {R k : Type} [CommRing R] [Field k] {m s : ℕ}
    (φ : R →+* k) (F : Poly R (m+s)) :
    map φ (zeroSection (m:=m) F)=freezeTrailing (0:Vec k s) (map φ F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [zeroSection,freezeTrailing]
  | add f g ih jh => simp only [map_add,ih,jh]
  | mul_X f j ih =>
    simp only [map_X,map_mul,ih]
    congr 1
    cases j using Fin.addCases <;> simp [zeroSection,freezeTrailing,Fin.append_left,Fin.append_right]

private theorem sectionSmoothTests {R : Type} [CommRing R] {m : ℕ} (F : Poly R m) :
    ∃ T : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ρ : R →+* l), (∀ t∈T, φ t=0 ↔ ρ t=0) →
      ((singularCone (map φ F)⊆{0}) ↔ (singularCone (map ρ F)⊆{0})) := by
  classical
  choose W constructible mem using singularChart_constructible F
  choose T test using fun j ↦ constructible_zeroTests (W j) (constructible j)
  refine ⟨Finset.univ.biUnion T,?_⟩
  intro k l _ _ _ _ φ ρ same
  let p := (⟨RingHom.ker φ, RingHom.ker_isPrime _⟩ : PrimeSpectrum R)
  let q := (⟨RingHom.ker ρ, RingHom.ker_isPrime _⟩ : PrimeSpectrum R)
  have iffBad (j : Fin m) : (∃ x∈singularCone (map φ F),x j≠0) ↔ ∃ x∈singularCone (map ρ F),x j≠0 :=
    (mem j k φ).symm.trans ((test j p q (fun _ h ↦ same _ (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,h⟩))).trans (mem j l ρ))
  constructor
  · intro clean x hx
    change x=0
    by_contra nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨y,hy,ne⟩ := (iffBad j).mpr ⟨x,hx,hj⟩
    exact ne (congrFun (show y=0 from clean hy) j)
  · intro clean x hx
    change x=0
    by_contra nz
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
    obtain ⟨y,hy,ne⟩ := (iffBad j).mp ⟨x,hx,hj⟩
    exact ne (congrFun (show y=0 from clean hy) j)

/-- The norm exponent for the joint certificate is fixed before the cubic. -/
theorem smoothBlock_reductionCertificate (K : Type) [Field K] [NumberField K] (m s : ℕ) :
    ∃ D : ℕ, ∀ T ≥ (2:ℝ), ∀ (F : Poly (𝓞 K) (m+s)), F.totalDegree≤3 →
      (∀ d, integralWidth (F.coeff d:K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      singularCone (geometric (freezeTrailing (0:Vec K s) f))⊆{0} →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z≠0 →
          effective (map ρ F)=effective f ∧
          singularCone (geometric (freezeTrailing (0:Vec k s) (map ρ F)))⊆{0} := by
  let n := m+s
  let p := FlagParameters n
  let P : Poly (Poly ℤ p) n := flagCubicModel X
  obtain ⟨H,rank⟩ := effectiveRank_reductionTests P
  obtain ⟨S,smooth⟩ := sectionSmoothTests (zeroSection (m:=m) (s:=s) P)
  obtain ⟨D,cert⟩ := tests_normProduct K (H ∪ S)
  refine ⟨D,?_⟩
  intro T big F deg width f clean
  let t (i : Fin p) := F.coeff ((Fintype.equivFin (flagCubicExponents n)).symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ P=F := smoothCubic_originalFamily F deg
  obtain ⟨z,nz,sz,keep⟩ := cert T t big (fun i ↦ width _)
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ unit
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let r := (algebraMap k (Alg k)).comp ρ
  have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have agree (v) (hv : v∈H ∪ S) : (r.comp θ) v=0 ↔ (g.comp θ) v=0 := by
    change algebraMap k (Alg k) (ρ (θ v))=0 ↔ g (θ v)=0
    rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective,map_eq_zero_iff _ inj]
    exact keep (RingHom.ker ρ) unit v hv
  have generic : map (g.comp θ) P=geometric f := by rw [←map_map,model];exact (map_map ..).symm
  have special : map (r.comp θ) P=geometric (map ρ F) := by rw [←map_map,model];exact (map_map ..).symm
  have rk := rank (Alg k) (Alg K) (r.comp θ) (g.comp θ) (fun v h ↦ agree v (Finset.mem_union_left _ h))
  rw [generic,special] at rk
  refine ⟨(effective_baseChange (E:=Alg k) _).symm.trans (rk.trans (effective_baseChange (E:=Alg K) f)),?_⟩
  have compare := smooth (Alg k) (Alg K) (r.comp θ) (g.comp θ) (fun v h ↦ agree v (Finset.mem_union_right _ h))
  rw [zeroSection_map,zeroSection_map,generic,special] at compare
  simpa only [geometric,freezeZeroBlock_map] using compare.mpr (by simpa only [geometric,freezeZeroBlock_map] using clean)

end DimensionGrowth
