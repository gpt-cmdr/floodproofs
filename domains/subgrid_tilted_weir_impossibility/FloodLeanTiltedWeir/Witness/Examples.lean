module

public import FloodLeanTiltedWeir.Spec.Models

@[expose] public section
noncomputable section
namespace FloodLeanTiltedWeir

theorem stages_witness : ∃ s, Stages s ∧ s = 2 := ⟨2, le_rfl, rfl⟩

theorem stiff_witness : ∃ z, Stiff z ∧ z < 0 :=
  ⟨-1, by norm_num [Stiff]⟩

theorem mode_witness : ∃ d, Mode d ∧ 0 < d ∧ d / 2 < 1 :=
  ⟨6 / 5, by norm_num [Mode]⟩

theorem wet_witness : ∃ L z b c g, Wet L z b c g ∧ g ≠ 0 ∧ b ≠ 0 ∧
    depth z b c g (-L / 2) ≠ depth z b c g (L / 2) :=
  ⟨2, 3, 1, 7, 2, by norm_num [Wet, depth, bed]⟩

theorem lake_witness : ∃ L z b c g, Wet L z b c g ∧ g = 0 ∧ b ≠ 0 :=
  ⟨2, 3, 1, 4, 0, by norm_num [Wet, depth, bed]⟩

theorem sheet_witness : ∃ L z b c g, Wet L z b c g ∧ g = -b ∧ b ≠ 0 ∧ z < c :=
  ⟨2, 3, 1, 4, -1, by norm_num [Wet, depth, bed]⟩

theorem crest_witness : ∃ a u c, Crest a u c ∧ u / c = 1 / 4 :=
  ⟨2, 1, 4, by norm_num [Crest]⟩

theorem sonic_witness : ∃ a u c, Crest a u c ∧ u / c = 1 :=
  ⟨2, 4, 4, by norm_num [Crest]⟩

end FloodLeanTiltedWeir
