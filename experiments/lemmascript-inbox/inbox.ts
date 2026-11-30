function journalOutcome(discardRemoved: boolean, actualDeleteCount: number): string | undefined {
  return discardRemoved && actualDeleteCount > 0 ? 'canceled' as const : undefined
}

function recordsClaim(outcome: string | undefined, inserted: string[]): boolean {
  return outcome === undefined && inserted.length === 0
}
