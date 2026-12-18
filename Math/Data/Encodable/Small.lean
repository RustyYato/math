module

public import Math.Logic.Small
public import Math.Data.Encodable.Defs

namespace Math

public instance [h: Countable α] : Small.{0} α :=
  have ⟨h⟩ := h
  .intro ℕ h
