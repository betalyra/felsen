import { Option, Schema, SchemaTransformation } from "effect";

export const OffsetCentsCodec = Schema.BigInt.pipe(
  Schema.decodeTo(
    Schema.BigInt,
    SchemaTransformation.transform({
      decode: (cents) => cents + 100n,
      encode: (offset) => offset - 100n,
    }),
  ),
);

export const PositiveCentsCodec = Schema.BigInt.pipe(
  Schema.decodeTo(
    Schema.BigInt,
    SchemaTransformation.transformOptional({
      decode: (input) =>
        Option.match(input, {
          onNone: () => Option.none(),
          onSome: (cents) => (cents > 0n ? Option.some(cents) : Option.none()),
        }),
      encode: (input) => input,
    }),
  ),
);
