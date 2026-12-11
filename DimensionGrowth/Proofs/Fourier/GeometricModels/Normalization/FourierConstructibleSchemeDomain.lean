/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleCurveOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineConstructibleCoordinates

/-! The Boolean equations of an original constructible Fourier domain as a
constructible subset of the whole prime spectrum of its reduced closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial Topology
open scoped Classical
namespace DimensionGrowth
open FourierConstructibleCurve CurveMarkedIdeal

variable {K : Type} [Field K] {n b : ℕ} (S : Set (Vec K n))
local notation "I₀" => vanishingIdeal K S
local notation "A₀" => Poly K n ⧸ (I₀)
local notation "D₀" f:arg => (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (I₀) f) : Set (PrimeSpectrum (A₀)))

/-- Interpret polynomial equations and inequations on arbitrary primes of
the fixed affine closure. -/
def Chart.schemeDomain (T : Chart K n) : Set (PrimeSpectrum (A₀)) :=
  (⋂ f ∈ (T.equations.toFinset : Set (Poly K n)), (D₀ f)ᶜ) ∩
  (⋂ f ∈ (T.inequations.toFinset : Set (Poly K n)), D₀ f)

theorem Chart.schemeDomain_constructible (T : Chart K n) : IsConstructible (T.schemeDomain S) :=
  (IsConstructible.biInter T.equations.toFinset.finite_toSet fun _ _ ↦
    PrimeSpectrum.isConstructible_basicOpen.compl).inter
    (IsConstructible.biInter T.inequations.toFinset.finite_toSet fun _ _ ↦ PrimeSpectrum.isConstructible_basicOpen)

theorem Chart.affinePoint_mem_schemeDomain (T : Chart K n) (x : zeroLocus K (I₀)) :
    affinePoint S x ∈ T.schemeDomain S ↔ x.val ∈ T.carrier := by
  have basic (f : Poly K n) : affinePoint S x ∈ D₀ f ↔ eval x.val f ≠ 0 := Iff.rfl
  simp only [Chart.schemeDomain,Set.mem_inter_iff,Set.mem_iInter,Set.mem_compl_iff,
    Finset.mem_coe,List.mem_toFinset,basic,not_not,Chart.carrier,Set.mem_ofPred_eq]

/-- Any bounded presentation of the original set supplies its constructible
locus in the reduced closure. -/
def fourierSchemeDomain (cx : complexity S b) : Set (PrimeSpectrum (A₀)) :=
  ⋃ T ∈ (cx.2.choose.toFinset : Set (Chart K n)), T.schemeDomain S

theorem fourierSchemeDomain_constructible (cx : complexity S b) : IsConstructible (fourierSchemeDomain S cx) :=
  IsConstructible.biUnion cx.2.choose.toFinset.finite_toSet (fun T _ ↦ T.schemeDomain_constructible S)

/-- For every original coordinate tuple in the closure, the closed evaluation
point belongs precisely when the tuple belongs to the specified set. -/
theorem affinePoint_mem_fourierSchemeDomain (cx : complexity S b) (x : zeroLocus K (I₀)) :
    affinePoint S x ∈ fourierSchemeDomain S cx ↔ x.val ∈ S := by
  simp only [fourierSchemeDomain,Set.mem_iUnion,Finset.mem_coe,List.mem_toFinset,
    exists_prop,Chart.affinePoint_mem_schemeDomain]
  exact Iff.of_eq (congrArg (fun Z ↦ x.val ∈ Z) cx.2.choose_spec.2.2.symm)

variable [IsAlgClosed K]

/-- A nonempty constructible subset of the reduced affine closure contains a
closed evaluation point with the original coordinates. -/
theorem fourierSchemeDomain_closedWitness (W : Set (PrimeSpectrum (A₀)))
    (cons : IsConstructible W) (live : W.Nonempty) : ∃ x : zeroLocus K (I₀), affinePoint S x ∈ W := by
  obtain ⟨p,hp⟩ := live
  let φ := Algebra.ofId K (A₀)
  obtain ⟨a,ha,_⟩ := (parameterPoint_mem_comap_image_iff φ W cons (AlgHom.id K K)).mp
    ⟨p,hp,Subsingleton.elim _ _⟩
  let q := Ideal.Quotient.mkₐ K (I₀)
  let x := affinePresentationCoordinates q a
  have eq : aeval (R := K) x = a.comp q := by ext i; simp [x,affinePresentationCoordinates]
  let z : zeroLocus K (I₀) := ⟨x,fun f hf ↦ (DFunLike.congr_fun eq f).trans (by
    change a (q f) = 0
    rw [show q f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero])⟩
  have ea : evaluation S z = a := by
    ext t
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact DFunLike.congr_fun eq f
  exact ⟨z,show parameterPoint (evaluation S z) ∈ W from ea.symm ▸ ha⟩

/-- The closed points of the constructible locus are exactly the evaluation
points of the original tuples. This also asserts that each such point is
closed, in every dimension. -/
theorem fourierSchemeDomain_closedPoints (cx : complexity S b) :
    {p : PrimeSpectrum (A₀) | IsClosed ({p} : Set (PrimeSpectrum (A₀))) ∧ p ∈ fourierSchemeDomain S cx} =
      affinePoint S '' {x : zeroLocus K (I₀) | x.val ∈ S} := by
  ext p
  constructor
  · rintro ⟨closed,belongs⟩
    have cs : IsConstructible ({p} : Set (PrimeSpectrum (A₀))) :=
      ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible closed.isOpen_compl).of_compl
    obtain ⟨x,hx⟩ := fourierSchemeDomain_closedWitness S {p} cs (Set.singleton_nonempty _)
    have eq : affinePoint S x = p := hx
    exact ⟨x,(affinePoint_mem_fourierSchemeDomain S cx x).mp (eq.symm ▸ belongs),eq⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(affinePoint S x).isClosed_singleton_iff_isMaximal.mpr
      (RingHom.ker_isMaximal_of_surjective (evaluation S x).toRingHom
        (fun a ↦ ⟨algebraMap K (A₀) a,(evaluation S x).commutes a⟩)),
      (affinePoint_mem_fourierSchemeDomain S cx x).mpr hx⟩

/-- On a finite-type affine spectrum over an algebraically closed field,
containment of constructible loci can be tested at all coordinate points. -/
theorem fourierSchemeDomain_subset_of_closedPoints {U W : Set (PrimeSpectrum (A₀))}
    (cU : IsConstructible U) (cW : IsConstructible W)
    (closed : ∀ x : zeroLocus K (I₀), affinePoint S x ∈ U → affinePoint S x ∈ W) : U ⊆ W := by
  intro p hp
  by_contra off
  obtain ⟨x,hx⟩ := fourierSchemeDomain_closedWitness S (U \ W) (cU.sdiff cW) ⟨p,hp,off⟩
  exact hx.2 (closed x hx.1)

/-- The geometric constructible locus is independent of the chosen bounded
presentation of its coordinate points. -/
theorem fourierSchemeDomain_presentation_independent {c : ℕ} (h : complexity S b) (h' : complexity S c) :
    fourierSchemeDomain S h = fourierSchemeDomain S h' := by
  apply Set.Subset.antisymm
  · exact fourierSchemeDomain_subset_of_closedPoints S (fourierSchemeDomain_constructible S h)
      (fourierSchemeDomain_constructible S h') (fun x ↦
        (affinePoint_mem_fourierSchemeDomain S h' x).mpr ∘ (affinePoint_mem_fourierSchemeDomain S h x).mp)
  · exact fourierSchemeDomain_subset_of_closedPoints S (fourierSchemeDomain_constructible S h')
      (fourierSchemeDomain_constructible S h) (fun x ↦
        (affinePoint_mem_fourierSchemeDomain S h x).mpr ∘ (affinePoint_mem_fourierSchemeDomain S h' x).mp)

end DimensionGrowth
