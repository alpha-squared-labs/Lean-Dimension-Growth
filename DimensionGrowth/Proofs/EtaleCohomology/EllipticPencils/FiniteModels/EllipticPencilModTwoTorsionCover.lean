/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverIncidence
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCoverReduction

/-! The module sheaf of the actual two-torsion is a direct summand of
the free sheaf on the cubic étale cover of its nonidentity points. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open AffineEtaleStalk EtaleCompactSections EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "W" => equation m d e
local notation "layer" => EllipticHalving.tower (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) 0
local notation "D" => (layer).Carrier
local notation "P" => torsionPointModules m d e 1
local notation "Q" => (P).presheaf
local notation "B" => fullTorsionAlgebra m d e 1
local notation "F₂" => ZMod 2

/-- The primitive degree-three étale object, with its given affine algebra. -/
abbrev primitiveTwoCover := siteObject A D (layer).etale
local notation "V" => primitiveTwoCover m d e
local notation "snd" => AlgHom.snd A A D

instance primitiveTwoCover_finite : IsFinite (V).hom := by
  let : Module.Finite A D := Module.Finite.of_basis (layer).basis.some
  exact (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A D))).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- The universal nonidentity point is the inclusion of the second
factor in Spec of the full two-torsion algebra A × D. -/
def primitiveTwoSection : (Q).obj (op V) :=
  ((P).coord _).symm ((sectionPoints (layer).etale V (𝟙 V)).comp snd)
local notation "z₀" => primitiveTwoSection m d e

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω]
local instance : AddCommGroup (B →ₐ[A] Ω) := EllipticHalving.chartGroup (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) 1 (FractionRing A) Ω
local instance : Module F₂ (B →ₐ[A] Ω) := EllipticHalving.chartModule (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) 1 (FractionRing A) Ω
local notation "Φ" => modulePoint A Ω
local notation "N" => (P).obj (CommAlgCat.of A Ω)
local notation "germ" y:arg => (Φ).toPresheafFiber V y Q z₀
local notation "coord" => (P).presheafStalkLinear (Ω := Ω) (inferInstance : Algebra.Etale A B)
local notation "coords" => (P).coord (CommAlgCat.of A Ω)
local notation "lift" => fibreAlgPoints (Ω := Ω) (layer).etale

theorem primitiveTwoSection_coordinates (y : (Φ).fiber.obj V) :
    (coords) ((coord) (germ y)) = ((lift) y).comp snd := by
  have eq := (P).presheafStalkEquiv_germ (Ω := Ω) (inferInstance : Algebra.Etale A B) V y z₀
  change (coord) (germ y) = (P).post (evaluateSection y) z₀ at eq
  have ct : (P).coord (sectionAlgebra A V) z₀ = ((sectionPoints (layer).etale V) (𝟙 V)).comp snd :=
    ((P).coord (sectionAlgebra A V)).apply_symm_apply _
  rw [eq,(P).natural,ct,← AlgHom.comp_assoc]
  have id := fibreAlgPoints_section (layer).etale y (𝟙 V)
  rw [(Φ).fiber.map_id] at id
  exact congrArg (fun g ↦ g.comp snd) id.symm

omit [IsSepClosed Ω] in
/-- The identity point is the first component of A × D. -/
theorem primitiveTwo_identity : (coords) (0:N) = (Algebra.ofId A Ω).comp (AlgHom.fst A A D) := rfl

local notation "M" => (Φ).presheafFiber.obj Q

/-- On a geometric fibre, the actual germs of the universal section
enumerate exactly the nonzero vectors of the two-torsion module. -/
def primitiveTwo_nonzeroEquiv : (Φ).fiber.obj V ≃ {x : ↑(M) // x ≠ 0} := by
  have nz (y : (Φ).fiber.obj V) : germ y ≠ 0 := by
    intro h
    have e := (primitiveTwoSection_coordinates m d e Ω y).symm.trans
      (congrArg (coords) ((congrArg (coord) h).trans (coord).map_zero))
    rw [primitiveTwo_identity] at e
    have val := DFunLike.congr_fun e ((1:A),(0:D))
    change (lift y) (0:D) = (algebraMap A Ω) (1:A) at val
    simp at val
  let f := fun y : (Φ).fiber.obj V ↦ (⟨germ y,nz y⟩ : {x : ↑(M) // x ≠ 0})
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro y w eq
    have he := congrArg (fun x : {v : ↑(M) // v ≠ 0} ↦ (coords) ((coord) x.val)) eq
    change (coords) ((coord) (germ y)) = (coords) ((coord) (germ w)) at he
    rw [primitiveTwoSection_coordinates,primitiveTwoSection_coordinates] at he
    exact (lift).injective (AlgHom.ext fun a ↦ DFunLike.congr_fun he ((0:A),a))
  · rintro ⟨v,nv⟩
    let a : (A × D) →ₐ[A] Ω := (coords) ((coord) v)
    rcases EllipticHalving.domainProduct_cases Ω a with ⟨u,lower⟩ | ⟨u,upper⟩
    · have base : u = Algebra.ofId A Ω := AlgHom.ext fun a ↦ u.commutes a
      have wrong : (coord) v = 0 := (coords).injective (lower.trans (by rw [base,primitiveTwo_identity]))
      exact (nv ((coord).injective (wrong.trans (coord).map_zero.symm))).elim
    · refine ⟨(lift).symm u,Subtype.ext ((coord).injective ((coords).injective ?_))⟩
      change (coords) ((coord) (germ ((lift).symm u))) = a
      rw [primitiveTwoSection_coordinates,(lift).apply_symm_apply]
      exact upper.symm

theorem primitiveTwo_incidence_fibre :
    IsIso ((Φ).presheafFiber.map (binaryCoverIncidence V Q z₀)) := by
  let b := (torsionModuleStalk_rankTwo m d e 1 Ω).some.map
    (((Φ).presheafToSheafCompSheafFiberIso (ModuleCat F₂)).app Q).toLinearEquiv
  let n := primitiveTwo_nonzeroEquiv m d e Ω
  let label := n.trans (b.equivFun.toEquiv.subtypeEquiv (p := fun x ↦ x ≠ 0) (q := fun x ↦ x ≠ 0)
    (fun _ ↦ b.equivFun.map_ne_zero_iff.symm))
  let := Fintype.ofEquiv {x : Fin 2 → F₂ // x ≠ 0} label.symm
  have card : Fintype.card ((Φ).fiber.obj V) = 3 := (Fintype.card_congr label).trans (by decide)
  apply binaryCoverIncidence_fibre V Q z₀ (Φ) card b
  intro v nv
  obtain ⟨i,eq⟩ := n.surjective ⟨v,nv⟩
  exact ⟨i,congrArg Subtype.val eq⟩

/-- The full two-torsion module is an actual global retract on the
entire geometric parameter open, before any cohomology functor is applied. -/
def modTwoTorsionCoverRetract : Retract (torsionModuleSheaf m d e 1) (coverPermutationSheaf F₂ V) := by
  apply binaryCoverIncidence_retract
  intro x
  let S := Spec (CommRingCat.of A)
  let L := SeparableClosure (Scheme.residueField S x)
  let p := geometricPoint x
  let f : A →+* L := (Spec.preimage p).hom
  let := f.toAlgebra
  have point : Spec.map (CommRingCat.ofHom (algebraMap A L)) = p := Spec.map_preimage p
  exact Eq.mp (congrArg (fun s : Spec (.of L) ⟶ S ↦ IsIso ((Scheme.pointSmallEtale s).presheafFiber.map
    (binaryCoverIncidence V Q z₀))) point) (primitiveTwo_incidence_fibre m d e L)

variable (k : Type) [Field k] [Fintype k] [Algebra k K]
open ArtinSchreierTwist
local notation "J" => (Spec (CommRingCat.of A)).smallEtaleTopology
local notation "Zₐ" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "ext₂" => Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0} (algebraMap F₂ (Level k 1)))

/-- Internal Hom of the two permutation sheaves, on the cubic
nonidentity cover and the original-field Artin–Schreier cover. -/
abbrev modTwoCoverHom := linearHomSheaf ((ext₂).obj (coverPermutationSheaf F₂ V)) (coverPermutationSheaf (Level k 1) Zₐ)

/-- The actual twisted two-torsion sheaf is a global direct summand of
the Hom of the two explicit finite-cover modules. -/
def modTwoCoverHomRetract (odd : ringChar k ≠ 2) :
    Retract (torsionTwistedDual m d e 1 k) (modTwoCoverHom m d e k) :=
  linearHomRetract ((modTwoTorsionCoverRetract m d e).map (ext₂)) (ArtinSchreierTwist.modTwoCharacterRetract
    (parameter m d e) (parameterCover_etale_over k m d e) (universal k F₂) odd)

/-- At precision one only the indicated finite-cover coefficients need
to be tested for compact detection. -/
theorem modTwoDetection_of_actualCovers
    (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e))) (odd : ringChar k ≠ 2)
    (coverTrace : compactTopDetected C.j (modTwoCoverHom m d e k)) :
    TopDualDetectionAt (k := k) m d e C 1 :=
  compactTopDetected_retract C.j (modTwoCoverHomRetract m d e k odd) coverTrace

end DimensionGrowth.FixedSquareEllipticOpen
