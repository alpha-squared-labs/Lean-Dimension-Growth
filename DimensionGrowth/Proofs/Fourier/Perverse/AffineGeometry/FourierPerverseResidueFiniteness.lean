/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteCoverFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageQuotientRing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.ConstructibleBigSiteIndependence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! At a single cohomological degree one can pass from the constant
prime field to every finite module of every prime-power precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (p a : ℕ) [Fact p.Prime]
local notation "R" => ZMod (p^(a+1))
local notation "F" => ZMod p
local notation "ρ" => ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero a)) (F)

private def residueModuleIso (P : PrimeSpectrum (R)) (M : ModuleCat.{1} (R))
    (e : M ≃ₗ[(R)] (R) ⧸ P.asIdeal) :
    (ModuleCat.restrictScalars.{1} (ρ)).obj (ModuleCat.of (F) (ULift.{1} (F))) ≅ M := by
  let A := (R) ⧸ P.asIdeal
  have hp : (p : A) = 0 := by
    change ((Ideal.Quotient.mk P.asIdeal) (p : R)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply P.isPrime.mem_of_pow_mem (a+1)
    rw [← Nat.cast_pow,ZMod.natCast_self]
    exact P.asIdeal.zero_mem
  have : CharP A p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  let h : (F) →+* A := ZMod.castHom (dvd_refl p) A
  have sur : Function.Surjective h := by
    intro y
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective r
    exact ⟨(n : F),(map_intCast h n).trans (map_intCast _ n).symm⟩
  let g := RingEquiv.ofBijective h ⟨h.injective,sur⟩
  have fac : h.comp (ρ) = Ideal.Quotient.mk P.asIdeal := Subsingleton.elim _ _
  let L := (ModuleCat.restrictScalars.{1} (ρ)).obj (ModuleCat.of (F) (ULift.{1} (F)))
  let l : L ≃ₗ[(R)] M :=
    { toFun := fun x ↦ e.symm (g x.down)
      invFun := fun y ↦ ULift.up (g.symm (e y))
      map_add' := fun x y ↦ by change e.symm (g (x.down+y.down)) = _; simp
      map_smul' := fun c x ↦ by
        change e.symm (h ((ρ) c * x.down)) = c • e.symm (h x.down)
        rw [map_mul,← e.symm.map_smul]
        exact congrArg (fun z ↦ e.symm (z * h x.down)) (DFunLike.congr_fun fac c)
      left_inv := fun x ↦ by change ULift.up (g.symm (e (e.symm (g x.down)))) = x; simp; cases x; rfl
      right_inv := fun x ↦ by change e.symm (g (g.symm (e x))) = x; simp }
  exact l.toModuleIso

/-- For an arbitrary morphism into a Noetherian scheme and a fixed q,
constructibility for the rank-one residue field implies constructibility
for every finite constant module over every positive p-power precision. -/
theorem rightDerived_constant_primePower_of_residue {X Y : Scheme.{0}} [IsNoetherian Y]
    (f : X ⟶ Y) (q : ℕ)
    (hc : IsConstructibleEtaleModule (F) (((etaleModuleDirectImage.{0,0} (F) f).rightDerived q).obj
      (unitSheaf (X := X) p)))
    (M : ModuleCat.{1} (R)) (fg : Module.Finite (R) M) :
    IsConstructibleEtaleModule (R) (((etaleModuleDirectImage.{0,0} (R) f).rightDerived q).obj
      ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (R))).obj M)) := by
  let C := constantSheaf X.smallEtaleTopology (ModuleCat.{1} (R))
  let D := etaleModuleDirectImage.{0,0} (R) f
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives D
  let Q := IsConstructibleEtaleModule (X := Y) (R)
  have : Q.IsSerreClass := constructibleSerre (R) Y
  have : (D.rightDerived q).Additive := E.additive q
  change Q ((D.rightDerived q).obj (C.obj (ModuleCat.of (R) M)))
  apply IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (A := (R)) (M := M)
    fg (motive := fun N _ _ _ ↦ Q ((D.rightDerived q).obj (C.obj (ModuleCat.of (R) N))))
  · intro N _ _ _ _
    exact Q.prop_of_isZero ((D.rightDerived q).map_isZero (C.map_isZero
      (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)))
  · intro N _ _ _ P e
    let site := BigEtaleSite.ofSet ({X,Y} : Set Scheme.{0})
    have hx : site.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
    have hy : site.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
    apply (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (R) site hy _).mpr
    apply isConstructibleEtaleModule_rightDerived_constantSheaf_of_restrictScalars site
      (X := site.obj X hx) (S := site.obj Y hy) f (ρ) (ZMod.castHom_surjective _) _ _
      (residueModuleIso p a P (ModuleCat.of (R) N) e) q
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (F) site hy _).mp hc
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ g₁ g₂ hinj hsurj hex h₁ h₃
    let T := ModuleCat.shortComplexOfCompEqZero g₁ g₂ (by ext x; exact hex.apply_apply_eq_zero x)
    have seq := (ModuleCat.shortComplex_shortExact T hex hinj hsurj).map_of_exact C
    exact Q.prop_X₂_of_exact (E.exact_map seq q) h₁ h₃

variable (k : Type) [Field k] [IsAlgClosed k]
local notation "V" => Spec (.of (MvPolynomial (Fin 3) k))
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V)) i
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (R) f
local notation "O" g:arg => (PrimeSpectrum.basicOpen g : (V).Opens)

/-- Three-space truncations at all p-adic precisions follow from the
single rank-one mod p degree-one assertion for finite étale covers of
nonempty basic opens D(g) in the original affine coordinates. The
zero locus of g can be singular and the cover can ramify there. -/
theorem hasThreeSpacePerverseTruncations_of_basicResidueCovers (hi : IsUnit (p : k))
    (hc : ∀ (g : MvPolynomial (Fin 3) k), g ≠ 0 →
      ∀ (S : Scheme.{0}) (v : S ⟶ (Scheme.Opens.toScheme (X := (V)) (O g))) [IsFinite v] [Etale v] [Surjective v],
        IsConstructibleEtaleModule (F) (((etaleModuleDirectImage.{0,0} (F) (v ≫ (Scheme.Opens.ι (X := (V)) (O g)))).rightDerived 1).obj
          (unitSheaf (X := S) p))) :
    HasVectorPerverseTruncations k 3 (R) := by
  apply hasVectorPerverseTruncations_of_window
  intro K ge le
  obtain ⟨A,na,la,lb⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 (-2)) (K.property.2 (-1))
  obtain ⟨B,nb,lc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule (R)
    (K.property.2 0) (K.property.2 0)
  obtain ⟨x,hx⟩ := nonempty_preirreducible_inter A.isOpen B.isOpen na nb
  obtain ⟨_,⟨g,rfl⟩,hxg,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    hx (A.isOpen.inter B.isOpen)
  let W : (V).Opens := O g
  have hg : g ≠ 0 := by rintro rfl; simp at hxg
  have ne : (W : Set (V)).Nonempty := ⟨x,hxg⟩
  have ra : Set.range W.ι.base ⊆ Set.range A.ι.base := by rw [W.range_ι,A.range_ι]; exact fun _ h ↦ (sub h).1
  have rb : Set.range W.ι.base ⊆ Set.range B.ι.base := by rw [W.range_ι,B.range_ι]; exact fun _ h ↦ (sub h).2
  have ls : ∀ i : ℤ, -2 ≤ i → i ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H i).obj K.obj)) := by
    intro i lo high
    rcases (show i=(-2) ∨ i=(-1) ∨ i=0 by omega) with rfl|rfl|rfl
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ la _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ lb _ ra
    · exact isFiniteTypeLocallyConstant_inverseImage_opensι_of_subset (R) _ lc _ rb
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k _ (by simpa using hi.pow (a+1)) K ge le W ne ls
  apply (vectorOpen_firstDirectImage_iff_finiteCovers (R) k 3 W ne).mpr _ _ (ls _ (by decide) (by decide))
  intro S v _ _ _ M fg
  exact rightDerived_constant_primePower_of_residue p a (v ≫ W.ι) 1 (hc g hg S v) M fg

end DimensionGrowth.Fourier
