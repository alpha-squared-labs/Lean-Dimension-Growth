/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiAdicFiniteGeneration
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiFiniteLisseLevels
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityConstructibleCutTower
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.FiniteCoefficientExactSequence

/-! At retained stalks the regular tower has the usual two-adic
coefficient filtration. The zero stalks have the same exact sequence. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.BettiPhaseGraph
open EndpointOrthogonality EtaleLinearHom EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
local notation "Λ" => Integral k
local notation "M" => ModuleCat.{0} (Λ)

/-- On each geometric point, all precisions and their reductions are
simultaneously regular or simultaneously zero. -/
@[expose] def RegularOrZeroStalks (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ X),
    Nonempty (regularCoefficientDiagram k ≅ D ⋙ (Scheme.pointSmallEtale p).sheafFiber) ∨
    IsZero (D ⋙ (Scheme.pointSmallEtale p).sheafFiber (A := M))

theorem regularOrZero_cut (D : ℕᵒᵖ ⥤ ModSheaf X (Λ))
    (L : ModSheaf X (Λ) ⥤ ModSheaf X (Λ)) [L.Additive] (S : Set X)
    (supp : ∀ F, FourierConstructibleStalks S F (L.obj F))
    (lc : ∀ n : ℕ, (D.obj (op n)).IsLocallyConstantIn _ (fun E ↦ Nonempty (E ≅ regularLevelModule k n)))
    (lift : ∀ n : ℕ, ∃ s, D.map (homOfLE n.le_succ).op ≫ s = (2:ℕ) • 𝟙 _) :
    RegularOrZeroStalks (D ⋙ L) := by
  intro Ω _ _ p
  let Φ := Scheme.pointSmallEtale p
  by_cases inside : p default ∈ S
  · let F := Φ.sheafFiber (A := M)
    have : F.Additive := F.additive_of_preserves_binary_products
    have coord (n : ℕ) : Nonempty ((L ⋙ F).obj (D.obj (op n)) ≅ regularLevelModule k n) := by
      let T := D.obj (op n)
      let P (E : M) := Nonempty (E ≅ regularLevelModule k n)
      obtain ⟨v⟩ : Nonempty Φ.fiber.Elements := IsCofiltered.nonempty
      have cov := (T.isLocallyConstantIn_iff P).mp (lc n) v.obj
      obtain ⟨U,g,hg,y,_⟩ := Φ.jointly_surjective _ cov v.val
      obtain ⟨E,⟨b⟩,⟨e⟩⟩ := (T.locallyConstantSieve_apply P g).mp hg
      exact ⟨((supp T Ω p).1 inside).some ≪≫ (frameGermIso T Φ y e).symm ≪≫ b⟩
    exact .inl ⟨regularTowerIso k _ (fun n ↦ regularReduction_epi_of_doubleLift _ (L ⋙ F) n (lift n)
      (coord (n+1)).some (coord n).some) (fun n ↦ ⟨(coord n).some.symm⟩)⟩
  · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ (supp (D.obj i) Ω p).2 inside)

omit [Fintype k] in
theorem regularOrZero_extension (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) {Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (hD : RegularOrZeroStalks D) : RegularOrZeroStalks (D ⋙ extensionByZero j (Λ)) := by
  intro Ω _ _ p
  by_cases h : p default ∈ Set.range j
  · let t := liftPointToOpen j p h
    let e := Functor.isoWhiskerLeft D (extensionByZero_interiorStalk (R := Λ) j t)
    have eq := liftPointToOpen_fac j p h
    rw [← eq]
    rcases hD Ω t with r | z
    · exact .inl ⟨r.some ≪≫ e.symm⟩
    · exact .inr (z.of_iso e)
  · exact .inr ((Functor.isZero_iff _).mpr fun i ↦ extensionByZero_geometricBoundary j (D.obj i) p h)

/-- On the original diagram the actual reduction to mod two has the
preceding precision as its kernel via multiplication by two. -/
theorem regularStalks_shortExact (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (hD : RegularOrZeroStalks D) (n : ℕ) :
    let q := D.map (homOfLE n.le_succ).op
    let r := D.map (homOfLE (Nat.succ_le_succ (Nat.zero_le n))).op
    ∃ (u : D.obj (op n) ⟶ D.obj (op (n+1))) (z : u ≫ r = 0),
      u ≫ q = 2 • 𝟙 _ ∧ (ShortComplex.mk u r z).ShortExact := by
  intro q r
  let P := geometricStalks X (Λ)
  have : ∀ x, (P x).Additive := fun x ↦ (P x).additive_of_preserves_binary_products
  have sur {i j : ℕᵒᵖ} (f : i ⟶ j) (x : X) : Function.Surjective ((P x).map (D.map f)) := by
    rcases hD _ (geometricPoint x) with h | z
    · have epi : Epi ((regularCoefficientDiagram k).map f) :=
        (ModuleCat.epi_iff_surjective _).mpr (reduce_surjective k f.unop.le)
      have iso := h.some.hom.naturality f
      exact (ModuleCat.epi_iff_surjective _).mp (epi_of_epi_fac iso.symm)
    · have : IsZero ((D ⋙ P x).obj j) := (Functor.isZero_iff _).mp z j
      exact fun y ↦ ⟨0,(map_zero _).trans ((ModuleCat.isZero_iff_subsingleton.mp this).elim _ _)⟩
  have : Epi q := (geometricStalks_conservative.jointlyReflectEpimorphisms.epi_iff q).mpr
    fun x ↦ (ModuleCat.epi_iff_surjective _).mpr (sur _ x)
  obtain ⟨u,z,fac,ex⟩ := FiniteCoefficientQuotients.exists_shortExact_of_reductions P
    geometricStalks_conservative q r 2 (2^n) (sur _ ·) (sur _ ·) (fun x ↦ by
      let F := D ⋙ P x
      rcases hD _ (geometricPoint x) with h | z
      · let b (j : ℕ) : F.obj (op j) ≃+ (Multiplicative k → ZMod (2^j)) :=
          (h.some.app (op j)).symm.toLinearEquiv.toAddEquiv.trans (MonoidAlgebra.coeffAddEquiv.trans
            (Finsupp.linearEquivFunOnFinite (ZMod (2^j)) (ZMod (2^j)) (Multiplicative k)).toAddEquiv)
        let coord (j v : ℕ) := Nonempty ((P x).obj (D.obj (op j)) ≃+ (Multiplicative k → ZMod v))
        exact ⟨Multiplicative k,inferInstance,⟨b n⟩,
          Eq.mp (congrArg (coord (n+1)) (pow_succ' (2:ℕ) n)) ⟨b (n+1)⟩,
          Eq.mp (congrArg (coord 1) (pow_one (2:ℕ))) ⟨b 1⟩⟩
      · have subs (i : ℕᵒᵖ) : Subsingleton ((P x).obj (D.obj i)) := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp z i)
        have := subs (op n)
        have := subs (op (n+1))
        have := subs (op 1)
        exact ⟨PEmpty,inferInstance,⟨(LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv⟩,
          ⟨(LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv⟩,⟨(LinearEquiv.ofSubsingleton (R := ℤ) _ _).toAddEquiv⟩⟩)
  refine ⟨u,z,(cancel_epi q).mp ?_,ex⟩
  rw [← Category.assoc,fac,Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul,Category.comp_id]

/-- Finiteness at the dyadic levels and geometric regularity of the
coefficient tower give finite-dimensionality after every specialization. -/
theorem regularStalks_cohomology_finite (D : ℕᵒᵖ ⥤ ModSheaf X (Λ)) (hD : RegularOrZeroStalks D)
    (ann : ∀ i : ℕᵒᵖ, 2^i.unop • 𝟙 (D.obj i) = 0) (d : ℕ)
    (fin : ∀ i, Finite (moduleCohomology (D.obj i) d)) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    let T := D ⋙ fourierModuleCohomologyFunctor X (Λ) d
    Module.Finite (Λ) ↑(limit T) ∧ Module.Finite Coeff ((ModuleCat.extendScalars (specialize k ι ψ)).obj (limit T)) := by
  intro T
  let H := fourierModuleCohomologyFunctor X (Λ) d
  have : ∀ i, Finite (T.obj i) := fin
  apply finiteTower_specialization T (fun i x ↦ ?_) (fun n x hx ↦ ?_) ι ψ
  · exact (ConcreteCategory.congr_hom (coefficientAnnihilator_map H (ann i)) x).trans (by rfl)
  · obtain ⟨u,z,fac,ex⟩ := regularStalks_shortExact D hD n
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ (shortExact_underlyingAbelian _ ex) x hx
    refine ⟨y,?_⟩
    have eq := ConcreteCategory.congr_hom (H.congr_map fac) y
    rw [H.map_comp,H.map_nsmul,H.map_id,ModuleCat.comp_apply] at eq
    exact eq.symm.trans (congrArg (H.map (D.map (homOfLE n.le_succ).op)) hy)

end DimensionGrowth.BettiPhaseGraph
